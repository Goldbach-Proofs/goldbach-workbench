"""Deterministic Lean 4 source scanner and package layout detector (zero AI)."""
from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .config import parse_lake_manifest

SEGMENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
HEADER_PREFIX_RE = re.compile(r"\s*(?:module\s+)?(?:prelude\s+)?")
# Consume a whole name even when the layout detector cannot represent it.
_IMPORT_PART = r"(?:«[^»]*»|[^\s.«»#@]+)"
IMPORT_RE = re.compile(
    r"(?:(?:public|private|meta)\s+)*import\b\s*(?:all\b\s*)?"
    rf"({_IMPORT_PART}(?:\.{_IMPORT_PART})*)\s*"
)
_IDENT_PART = r"(?:«[^»]+»|[A-Za-z_\u0080-\uffff][A-Za-z0-9_'\u0080-\uffff]*)"
_QUAL_IDENT = rf"{_IDENT_PART}(?:\.{_IDENT_PART})*"
DECL_START_RE = re.compile(
    r"^(?P<indent>[ \t]*)"
    r"(?:(?:@\[[^\]]*\]\s+)*)"
    r"(?:(?P<vis>private|protected)\s+)?"
    r"(?:(?P<mods>(?:noncomputable|partial|unsafe|scoped|local)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|axiom|opaque|instance)"
    rf"(?:\s+(?P<name>{_QUAL_IDENT}))?"
    r"(?=\s|$|[:({\[⦃])"
)
NAMESPACE_RE = re.compile(rf"^[ \t]*namespace\s+({_QUAL_IDENT})\s*$")
SECTION_RE = re.compile(rf"^[ \t]*section(?:\s+({_QUAL_IDENT}))?\s*$")
END_RE = re.compile(rf"^[ \t]*end(?:\s+({_QUAL_IDENT}))?\s*$")
_CHAR_LIT_RE = re.compile(r"^'(?:[^'\\\n]|\\(?:[nrt\"'\\]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'")
_IDENT_CHAR_RE = re.compile(r"[A-Za-z0-9_'\u0080-\uffff]")

SORRY_RE = re.compile(r"(?<!\.)\b(?:sorry|admit)\b")
NATIVE_DECIDE_RE = re.compile(r"(?<!\.)\b(?:native_decide|bv_decide|ofReduceBool|ofReduceNat|trustCompiler)\b")
UNSAFE_RE = re.compile(r"(?<!\.)\b(?:unsafe|partial|implemented_by|extern)\b")
META_RE = re.compile(r"(?<!\.)\b(?:macro|macro_rules|elab|syntax|declare_syntax_cat|run_cmd|run_meta|initialize)\b")
AXIOM_DECL_RE = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\s+")

BIDI_OR_INVISIBLE = frozenset(
    {
        "\u200b", "\u200c", "\u200d", "\u200e", "\u200f",
        "\u202a", "\u202b", "\u202c", "\u202d", "\u202e",
        "\u2066", "\u2067", "\u2068", "\u2069", "\ufeff",
    }
)

SKIP_DIRS = frozenset(
    {
        ".git", ".lake", ".wb", ".build_cache", "build", "__pycache__",
        "node_modules", ".vscode", ".github", ".circleci",
    }
)


@dataclass
class DeclInfo:
    full_name: str
    short_name: str
    kind: str  # theorem | lemma | def | abbrev | structure | class | inductive | axiom | opaque | instance
    visibility: str  # public | private | protected
    module: str
    package: str
    line: int
    end_line: int
    signature: str
    body: str = ""
    docstring: str = ""
    has_sorry: bool = False
    nat_sub_risk: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "full_name": self.full_name,
            "short_name": self.short_name,
            "kind": self.kind,
            "visibility": self.visibility,
            "module": self.module,
            "package": self.package,
            "line": self.line,
            "end_line": self.end_line,
            "signature": self.signature,
            "body": self.body,
            "docstring": self.docstring,
            "has_sorry": self.has_sorry,
            "nat_sub_risk": self.nat_sub_risk,
        }


@dataclass
class StaticFlag:
    code: str
    severity: str  # info | warning | error
    message: str
    line: int | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "code": self.code,
            "severity": self.severity,
            "message": self.message,
            "line": self.line,
        }


@dataclass
class ScannedModule:
    module: str
    package: str
    relpath: str
    abs_path: Path
    source_sha256: str
    size_bytes: int
    line_count: int
    imports: list[str] = field(default_factory=list)
    declarations: list[DeclInfo] = field(default_factory=list)
    has_sorry: bool = False
    static_flags: list[StaticFlag] = field(default_factory=list)


@dataclass
class DiscoveredLayout:
    local_path: Path
    lean_root: Path
    toolchain: str
    mathlib_rev: str
    package_revs: dict[str, str]
    lake_libs: list[str]
    roots: list[str]
    modules: dict[str, Path]  # module_name -> abs_path


def strip_lean_comments_and_extract_docstrings(text: str) -> tuple[str, dict[int, str]]:
    """Strip nested `/- ... -/` and `-- ...` comments and mask string/char literals preserving line numbers.

    Returns (cleaned_text_same_line_count, {docstring_end_line_1based: docstring_body}).
    """
    n = len(text)
    last_quote_end = text.rfind("»")
    out: list[str] = []
    docstrings: dict[int, str] = {}
    i = 0
    line = 1
    in_str = False

    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                nxt = text[i + 1]
                out.append(" ")
                if nxt == "\n":
                    out.append("\n")
                    line += 1
                else:
                    out.append(" ")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append('"')
            elif ch == "\n":
                out.append("\n")
                line += 1
            else:
                # Mask string literal body so tokens like `"sorry"` never trigger static code red flags
                out.append(" ")
            i += 1
            continue

        # Comment delimiters inside a quoted identifier are part of its name.
        if ch == "«" and i < last_quote_end:
            end = text.find("»", i + 1)
            out.append(text[i : end + 1])
            line += text.count("\n", i, end)
            i = end + 1
            continue

        # Character literal (e.g. `'"'`, `'\n'`, `'a'`), avoiding identifier primes like `foo'`
        if ch == "'" and (i == 0 or not _IDENT_CHAR_RE.match(text[i - 1])):
            m_char = _CHAR_LIT_RE.match(text[i : i + 10])
            if m_char:
                span = m_char.end()
                out.append("'" + " " * max(0, span - 2) + "'")
                i += span
                continue

        if ch == '"':
            in_str = True
            out.append('"')
            i += 1
            continue

        # Line comment -- ...
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Block comment /- ... -/ (nested) or docstring /-- ... -/
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            is_doc = i + 2 < n and text[i + 2] == "-" and (i + 3 >= n or text[i + 3] != "-")
            start_doc = i + 3 if is_doc else -1
            depth = 1
            out.append(" ")
            out.append(" ")
            i += 2
            while i < n and depth > 0:
                c = text[i]
                if c == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    out.append(" ")
                    out.append(" ")
                    i += 2
                    continue
                if c == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    end_doc = i
                    out.append(" ")
                    out.append(" ")
                    i += 2
                    if depth == 0 and is_doc and start_doc >= 0:
                        docstrings[line] = text[start_doc:end_doc].strip()
                    continue
                if c == "\n":
                    out.append("\n")
                    line += 1
                else:
                    out.append(" ")
                i += 1
            continue

        if ch == "\n":
            line += 1
        out.append(ch)
        i += 1

    return "".join(out), docstrings


def _extract_definition_body(raw_lines: list[str], clean_lines: list[str], start_idx: int, end_idx: int, limit: int = 6000) -> str:
    """Extract the full source body of a definition/structure/inductive/axiom (preserving RHS and fields)."""
    # Trim trailing scope directives / blank lines / attributes belonging to the next declaration
    hi = end_idx
    while hi > start_idx + 1:
        c = clean_lines[hi - 1].strip()
        if (
            c == ""
            or END_RE.match(clean_lines[hi - 1])
            or NAMESPACE_RE.match(clean_lines[hi - 1])
            or SECTION_RE.match(clean_lines[hi - 1])
            or c.startswith("@[")
            or c.startswith("open ")
            or c.startswith("variable ")
            or c.startswith("universe ")
            or c.startswith("set_option ")
        ):
            hi -= 1
            continue
        break
    snippet = "\n".join(raw_lines[start_idx:hi]).strip()
    if len(snippet) > limit:
        snippet = snippet[: limit - 24].rstrip() + "\n-- ... (truncated)"
    return snippet


def _extract_signature(clean_lines: list[str], start_idx: int, end_idx: int) -> str:
    """Extract readable declaration header up to `:=` or `where`."""
    buf: list[str] = []
    limit = min(end_idx, start_idx + 14)
    for idx in range(start_idx, limit):
        line = clean_lines[idx]
        cut = len(line)
        for token in (":=", " where"):
            pos = line.find(token)
            if pos != -1 and pos < cut:
                cut = pos
        part = line[:cut].rstrip()
        if part.strip():
            buf.append(part.strip())
        if cut < len(line):
            break
    sig = " ".join(buf)
    sig = re.sub(r"\s+", " ", sig).strip()
    if len(sig) > 600:
        sig = sig[:597] + "..."
    return sig


def _check_nat_sub_risk(signature: str) -> bool:
    """Heuristic semantic red flag: subtraction `-` in a theorem/lemma signature referencing Nat/ℕ."""
    if " - " not in signature:
        return False
    return bool(re.search(r"\bNat\b|ℕ", signature))


def scan_lean_module(module: str, package: str, abs_path: Path, lean_root: Path) -> ScannedModule:
    raw = abs_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    relpath = abs_path.resolve().relative_to(lean_root.resolve()).as_posix()
    text = raw.decode("utf-8", errors="replace")
    lines = text.splitlines()

    flags: list[StaticFlag] = []
    if b"\r" in raw:
        flags.append(StaticFlag("crlf", "warning", "CRLF line endings found; Goldbach CI requires LF"))
    if any(ch in BIDI_OR_INVISIBLE for ch in text):
        flags.append(StaticFlag("bidi_invisible", "error", "Bidi or invisible Unicode character detected"))

    cleaned, docstrings = strip_lean_comments_and_extract_docstrings(text)
    clean_lines = cleaned.splitlines()

    # 1. Lean headers may start with module and/or prelude. Match from the
    # current position only, so imports can span lines but never skip a command.
    imports: list[str] = []
    seen_imps: set[str] = set()
    pos = HEADER_PREFIX_RE.match(cleaned).end()
    while m := IMPORT_RE.match(cleaned, pos):
        pos = m.end()
        # Only unquote complete ASCII segments. A dot inside a quoted name
        # must never be reinterpreted as a directory separator.
        parts = m.group(1).split(".")
        parts = [p[1:-1] if p.startswith("«") and p.endswith("»") else p for p in parts]
        if not all(SEGMENT_RE.fullmatch(p) for p in parts):
            continue
        mod = ".".join(parts)
        if mod not in seen_imps:
            seen_imps.add(mod)
            imports.append(mod)

    # 2. Extract declarations while tracking namespace/section scope
    scope_stack: list[tuple[str, str]] = []  # (kind: "namespace"|"section", name)
    raw_decls: list[tuple[int, str, str, str, str, str]] = []  # (line_idx, kind, vis, short, full, doc)

    def current_ns() -> str:
        parts = [name for kind, name in scope_stack if kind == "namespace" and name]
        return ".".join(parts)

    for idx, line in enumerate(clean_lines):
        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            for seg in m_ns.group(1).split("."):
                if seg:
                    scope_stack.append(("namespace", seg))
            continue
        m_sec = SECTION_RE.match(line)
        if m_sec:
            sec_name = m_sec.group(1) or ""
            if sec_name:
                for seg in sec_name.split("."):
                    if seg:
                        scope_stack.append(("section", seg))
            else:
                scope_stack.append(("section", ""))
            continue
        m_end = END_RE.match(line)
        if m_end:
            target = m_end.group(1) or ""
            if target:
                # Lean 4 `end A.B` closes `B` then `A` (preserving outer namespaces when `end B` closes only `B`).
                for seg in reversed([s for s in target.split(".") if s]):
                    for pos in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[pos][1] == seg:
                            del scope_stack[pos]
                            break
            elif scope_stack:
                scope_stack.pop()
            continue

        m_decl = DECL_START_RE.match(line)
        if m_decl:
            kind = m_decl.group("kind")
            vis = m_decl.group("vis") or "public"
            raw_name = m_decl.group("name") or ""
            if kind == "instance":
                # Anonymous `instance : Foo` has no explicit name token (or matched a keyword/binder)
                if not raw_name or raw_name in ("where", "by", "fun", "match"):
                    short = f"<instance@{idx + 1}>"
                else:
                    short = raw_name
            else:
                if not raw_name:
                    continue
                short = raw_name
            ns = current_ns()
            if short.startswith("_root_."):
                full = short.removeprefix("_root_.")
            elif short.startswith("<instance@"):
                full = f"{ns}.{short}" if ns else short
            elif ns:
                full = f"{ns}.{short}"
            else:
                full = short

            # Find attached docstring immediately preceding declaration (allowing blank / @[...] lines)
            doc = ""
            probe = idx
            while probe > 0:
                prev_line_no = probe  # 1-based line number of idx-1 is idx
                if prev_line_no in docstrings:
                    doc = docstrings[prev_line_no]
                    break
                prev_clean = clean_lines[probe - 1].strip()
                if prev_clean == "" or prev_clean.startswith("@["):
                    probe -= 1
                    continue
                break
            raw_decls.append((idx, kind, vis, short, full, doc))

    declarations: list[DeclInfo] = []
    def_like_kinds = {"def", "abbrev", "structure", "class", "inductive", "axiom", "opaque"}
    for pos, (start_idx, kind, vis, short, full, doc) in enumerate(raw_decls):
        end_idx = raw_decls[pos + 1][0] if pos + 1 < len(raw_decls) else len(clean_lines)
        body_slice = "\n".join(clean_lines[start_idx:end_idx])
        sig = _extract_signature(clean_lines, start_idx, end_idx)
        body_src = _extract_definition_body(lines, clean_lines, start_idx, end_idx) if kind in def_like_kinds else ""
        decl_has_sorry = bool(SORRY_RE.search(body_slice))
        nat_risk = kind in ("theorem", "lemma") and _check_nat_sub_risk(sig)
        declarations.append(
            DeclInfo(
                full_name=full,
                short_name=short,
                kind=kind,
                visibility=vis,
                module=module,
                package=package,
                line=start_idx + 1,
                end_line=end_idx,
                signature=sig,
                body=body_src,
                docstring=doc,
                has_sorry=decl_has_sorry,
                nat_sub_risk=nat_risk,
            )
        )

    # 3. Module-wide deterministic red flags
    has_sorry = bool(SORRY_RE.search(cleaned))
    if has_sorry:
        m = SORRY_RE.search(cleaned)
        ln = cleaned[: m.start()].count("\n") + 1 if m else None
        flags.append(StaticFlag("has_sorry", "warning", "Contains `sorry` or `admit`", line=ln))
    m_nat = NATIVE_DECIDE_RE.search(cleaned)
    if m_nat:
        ln = cleaned[: m_nat.start()].count("\n") + 1
        flags.append(
            StaticFlag(
                "native_decide_or_reduce",
                "error",
                f"Kernel-bypassing token `{m_nat.group(0)}` detected",
                line=ln,
            )
        )
    m_ax = AXIOM_DECL_RE.search(cleaned)
    if m_ax:
        ln = cleaned[: m_ax.start()].count("\n") + 1
        flags.append(StaticFlag("custom_axiom", "error", "Custom `axiom` declaration detected", line=ln))
    m_uns = UNSAFE_RE.search(cleaned)
    if m_uns:
        ln = cleaned[: m_uns.start()].count("\n") + 1
        flags.append(
            StaticFlag("unsafe_or_partial", "warning", f"Uses `{m_uns.group(0)}` (blocked in strict CI)", line=ln)
        )
    m_meta = META_RE.search(cleaned)
    if m_meta:
        ln = cleaned[: m_meta.start()].count("\n") + 1
        flags.append(
            StaticFlag("metaprogramming", "info", f"Contains metaprogramming keyword `{m_meta.group(0)}`", line=ln)
        )

    return ScannedModule(
        module=module,
        package=package,
        relpath=relpath,
        abs_path=abs_path.resolve(),
        source_sha256=sha,
        size_bytes=len(raw),
        line_count=len(lines),
        imports=imports,
        declarations=declarations,
        has_sorry=has_sorry,
        static_flags=flags,
    )


def _parse_lakefile_libs(lake_dir: Path) -> tuple[list[str], Path | None]:
    """Parse [[lean_lib]] names and optional top-level srcDir from lakefile.toml or lakefile.lean."""
    toml_path = lake_dir / "lakefile.toml"
    lean_path = lake_dir / "lakefile.lean"
    libs: list[str] = []
    src_dir: Path | None = None

    if toml_path.is_file():
        text = toml_path.read_text(encoding="utf-8", errors="replace")
        parsed_toml: dict[str, Any] | None = None
        try:
            import tomllib  # Python 3.11+

            parsed_toml = tomllib.loads(text)
        except Exception:
            parsed_toml = None

        if isinstance(parsed_toml, dict):
            top_src = parsed_toml.get("srcDir")
            if isinstance(top_src, str) and top_src.strip():
                cand = (lake_dir / top_src.strip()).resolve()
                if cand.is_dir():
                    src_dir = cand
            lean_libs = parsed_toml.get("lean_lib")
            if isinstance(lean_libs, list):
                for entry in lean_libs:
                    if not isinstance(entry, dict):
                        continue
                    nm = str(entry.get("name", "")).strip()
                    if nm and nm not in libs:
                        libs.append(nm)
                    roots = entry.get("roots")
                    if isinstance(roots, list):
                        for rv in roots:
                            r = str(rv).strip().split(".")[0]
                            if r and r not in libs:
                                libs.append(r)
        else:
            # Python 3.10 zero-dep fallback: strip line comments, parse top-level srcDir before first table header
            no_comments = re.sub(r"(?m)#[^\n]*$", "", text)
            first_hdr = re.search(r"(?m)^\s*\[", no_comments)
            top_section = no_comments[: first_hdr.start()] if first_hdr else no_comments
            m_src = re.search(r"""(?m)^\s*srcDir\s*=\s*["']([^"']+)["']""", top_section)
            if m_src:
                cand = (lake_dir / m_src.group(1)).resolve()
                if cand.is_dir():
                    src_dir = cand
            blocks = re.split(r"(?m)^\s*\[\[", no_comments)
            for blk in blocks[1:]:
                if not blk.startswith("lean_lib]]"):
                    continue
                # Stop at any subsequent table header inside or after the block
                sub_hdr = re.search(r"(?m)^\s*\[", blk[len("lean_lib]]") :])
                body = blk[: len("lean_lib]]") + sub_hdr.start()] if sub_hdr else blk
                m_name = re.search(r"""(?m)^\s*name\s*=\s*["']([^"']+)["']""", body)
                if m_name:
                    nm = m_name.group(1).strip()
                    if nm and nm not in libs:
                        libs.append(nm)
                m_roots = re.search(r"(?s)^\s*roots\s*=\s*\[([^\]]*)\]", body, re.M)
                if m_roots:
                    for rm in re.finditer(r"""["']([^"']+)["']""", m_roots.group(1)):
                        r = rm.group(1).strip().split(".")[0]
                        if r and r not in libs:
                            libs.append(r)
    elif lean_path.is_file():
        text = lean_path.read_text(encoding="utf-8", errors="replace")
        for m in re.finditer(r"(?m)^\s*lean_lib\s+«?([A-Za-z_][A-Za-z0-9_]*)»?", text):
            name = m.group(1)
            if name not in libs:
                libs.append(name)
        m_src = re.search(r'srcDir\s*:=\s*"([^"]+)"', text)
        if m_src:
            cand = (lake_dir / m_src.group(1)).resolve()
            if cand.is_dir():
                src_dir = cand

    return libs, src_dir


def discover_package_layout(
    pkg_path: Path,
    *,
    explicit_lean_root: Path | None = None,
    only_roots: list[str] | None = None,
    exclude_modules: list[str] | None = None,
) -> DiscoveredLayout:
    """Discover Lean modules and metadata from either a Lake repo or a pure lean/ source project."""
    local_path = pkg_path.expanduser().resolve()
    if not local_path.exists():
        raise FileNotFoundError(f"Package path does not exist: {local_path}")

    # Locate metadata (lean-toolchain, lake-manifest.json, lakefile.*)
    meta_dir = local_path
    if not (local_path / "lakefile.toml").is_file() and not (local_path / "lakefile.lean").is_file():
        if (local_path / "lean" / "lakefile.toml").is_file() or (local_path / "lean" / "lakefile.lean").is_file():
            meta_dir = local_path / "lean"

    toolchain = ""
    for tc_cand in (meta_dir / "lean-toolchain", local_path / "lean-toolchain"):
        if tc_cand.is_file():
            toolchain = tc_cand.read_text(encoding="utf-8").strip()
            break

    mathlib_rev, pkg_revs = parse_lake_manifest(meta_dir / "lake-manifest.json")
    if not mathlib_rev and meta_dir != local_path:
        mathlib_rev, pkg_revs = parse_lake_manifest(local_path / "lake-manifest.json")

    lake_libs, lake_src_dir = _parse_lakefile_libs(meta_dir)

    if explicit_lean_root is not None:
        lean_root = explicit_lean_root.expanduser().resolve()
    elif lake_src_dir is not None:
        lean_root = lake_src_dir
    elif meta_dir != local_path:
        lean_root = meta_dir
    elif (local_path / "lean").is_dir() and any((local_path / "lean").rglob("*.lean")):
        lean_root = (local_path / "lean").resolve()
    else:
        lean_root = local_path

    if not lean_root.is_dir():
        raise FileNotFoundError(f"Resolved lean_root is not a directory: {lean_root}")

    excluded = set(exclude_modules or ())
    allowed_roots = set(only_roots or ())
    if not allowed_roots and lake_libs:
        # Keep Lake library roots if they actually exist under lean_root (skips lean_exe Main/CheckLemma).
        existing_lake_roots = {
            lib
            for lib in lake_libs
            if (lean_root / lib).is_dir() or (lean_root / f"{lib}.lean").is_file()
        }
        if existing_lake_roots:
            allowed_roots = existing_lake_roots

    modules: dict[str, Path] = {}
    discovered_roots: set[str] = set()

    for lean_file in sorted(lean_root.rglob("*.lean")):
        rel = lean_file.relative_to(lean_root)
        parts = rel.parts
        if any(p in SKIP_DIRS or p.startswith(".") for p in parts[:-1]):
            continue
        stem = lean_file.stem
        if stem.startswith("_") or lean_file.name in ("lakefile.lean",):
            continue
        mod_parts = list(parts[:-1]) + [stem]
        if any(not SEGMENT_RE.match(seg) for seg in mod_parts):
            continue
        top_root = mod_parts[0]
        if allowed_roots and top_root not in allowed_roots:
            continue
        mod_name = ".".join(mod_parts)
        if mod_name in excluded or any(mod_name.startswith(ex + ".") for ex in excluded):
            continue
        modules[mod_name] = lean_file.resolve()
        discovered_roots.add(top_root)

    return DiscoveredLayout(
        local_path=local_path,
        lean_root=lean_root,
        toolchain=toolchain,
        mathlib_rev=mathlib_rev,
        package_revs=pkg_revs,
        lake_libs=lake_libs,
        roots=sorted(discovered_roots),
        modules=modules,
    )
