"""Workbench configuration, environment detection, and CI baseline alignment."""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS_DEFAULT = ["propext", "Classical.choice", "Quot.sound"]

# Core Lean 4 + Mathlib ecosystem import prefixes.
# Project-specific foundation modules (e.g. ResearchSupport, Main, Statements, Lib, New)
# are resolved dynamically by checking actual precompiled `.olean` presence under base_lean_dir
# so generic projects using `Main`/`Lib`/`Statements` are never misclassified as base imports.
BASE_IMPORT_PREFIXES = (
    "Init",
    "Std",
    "Lean",
    "Lake",
    "Batteries",
    "Aesop",
    "Qq",
    "Plausible",
    "ImportGraph",
    "ProofWidgets",
    "LeanSearchClient",
    "Cli",
    "Mathlib",
)

GRH_BASE_PREFIXES = ("Main", "Statements", "Lib", "New")


@dataclass
class PackageSpec:
    name: str
    kind: str  # "library" | "paper"
    source: str
    local_path: str
    lean_root: str
    roots: list[str] = field(default_factory=list)
    exclude_modules: list[str] = field(default_factory=list)
    toolchain: str = ""
    mathlib_rev: str = ""
    alignment_status: str = "aligned"  # aligned | inherited | mismatch
    alignment_notes: str = ""
    enabled: bool = True
    imported_at: str = ""
    git_rev: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> PackageSpec:
        return cls(
            name=str(data["name"]),
            kind=str(data.get("kind", "library")),
            source=str(data.get("source", "")),
            local_path=str(data["local_path"]),
            lean_root=str(data["lean_root"]),
            roots=[str(x) for x in data.get("roots", [])],
            exclude_modules=[str(x) for x in data.get("exclude_modules", [])],
            toolchain=str(data.get("toolchain", "")),
            mathlib_rev=str(data.get("mathlib_rev", "")),
            alignment_status=str(data.get("alignment_status", "aligned")),
            alignment_notes=str(data.get("alignment_notes", "")),
            enabled=bool(data.get("enabled", True)),
            imported_at=str(data.get("imported_at", "")),
            git_rev=str(data.get("git_rev", "")),
        )


@dataclass
class ReadbackConfig:
    enabled: bool = False
    endpoint: str = ""  # OpenAI-compatible / Ollama URL, e.g. http://127.0.0.1:11434/v1/chat/completions
    model: str = ""
    api_key_env: str = ""
    timeout_s: int = 120

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any] | None) -> ReadbackConfig:
        if not data:
            return cls()
        return cls(
            enabled=bool(data.get("enabled", False)),
            endpoint=str(data.get("endpoint", "")),
            model=str(data.get("model", "")),
            api_key_env=str(data.get("api_key_env", "")),
            timeout_s=int(data.get("timeout_s", 120)),
        )


@dataclass
class WorkbenchConfig:
    workbench_root: Path
    base_lean_dir: Path
    lean_bin: str
    lake_bin: str
    toolchain: str
    mathlib_rev: str
    base_snapshot_id: str
    lean_version_string: str = ""
    leanchecker_bin: str = ""
    leck_bin: str = ""
    leck_worker_bin: str = ""
    fast_kernel_bin: str = ""
    max_parallel: int = 4
    memory_limit_mb: int = 16384
    allowed_axioms: list[str] = field(default_factory=lambda: list(ALLOWED_AXIOMS_DEFAULT))
    packages: list[PackageSpec] = field(default_factory=list)
    readback: ReadbackConfig = field(default_factory=ReadbackConfig)
    created_at: str = ""

    @property
    def wb_dir(self) -> Path:
        return self.workbench_root / ".wb"

    @property
    def config_path(self) -> Path:
        return self.wb_dir / "workbench.json"

    @property
    def catalog_path(self) -> Path:
        return self.wb_dir / "catalog.sqlite3"

    @property
    def olean_dir(self) -> Path:
        return self.wb_dir / "olean"

    @property
    def cache_dir(self) -> Path:
        return self.wb_dir / "cache"

    @property
    def repos_dir(self) -> Path:
        return self.wb_dir / "repos"

    @property
    def tmp_dir(self) -> Path:
        return self.wb_dir / "tmp"

    @property
    def reports_dir(self) -> Path:
        return self.wb_dir / "reports"

    @property
    def papers_dir(self) -> Path:
        return self.workbench_root / "papers"

    @property
    def workspace_dir(self) -> Path:
        return self.workbench_root / "workspace"

    @property
    def leck_store_dir(self) -> Path:
        return self.cache_dir / "leck"

    def ensure_dirs(self) -> None:
        for d in (
            self.workbench_root,
            self.wb_dir,
            self.olean_dir,
            self.cache_dir / "olean",
            self.cache_dir / "ilean",
            self.leck_store_dir / "records",
            self.leck_store_dir / "objects",
            self.repos_dir,
            self.tmp_dir,
            self.reports_dir,
            self.papers_dir,
            self.workspace_dir,
        ):
            d.mkdir(parents=True, exist_ok=True)

    def save(self) -> None:
        self.ensure_dirs()
        payload = {
            "schema_version": 1,
            "workbench_root": str(self.workbench_root.resolve()),
            "base_lean_dir": str(self.base_lean_dir.resolve()),
            "lean_bin": self.lean_bin,
            "lake_bin": self.lake_bin,
            "toolchain": self.toolchain,
            "mathlib_rev": self.mathlib_rev,
            "base_snapshot_id": self.base_snapshot_id,
            "lean_version_string": self.lean_version_string,
            "leanchecker_bin": self.leanchecker_bin,
            "leck_bin": self.leck_bin,
            "leck_worker_bin": self.leck_worker_bin,
            "fast_kernel_bin": self.fast_kernel_bin,
            "max_parallel": self.max_parallel,
            "memory_limit_mb": self.memory_limit_mb,
            "allowed_axioms": self.allowed_axioms,
            "packages": [p.to_dict() for p in self.packages],
            "readback": self.readback.to_dict(),
            "created_at": self.created_at or now_iso(),
        }
        fd, tmp_name = tempfile.mkstemp(dir=self.wb_dir, prefix=".workbench-", suffix=".tmp")
        tmp = Path(tmp_name)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(json.dumps(payload, indent=2, ensure_ascii=False) + "\n")
            os.replace(tmp, self.config_path)
        finally:
            tmp.unlink(missing_ok=True)

    @classmethod
    def load(cls, workbench_root: Path) -> WorkbenchConfig:
        root = workbench_root.resolve()
        cfg_path = root / ".wb" / "workbench.json"
        if not cfg_path.is_file():
            raise FileNotFoundError(
                f"Workbench not initialized at {root} (missing {cfg_path}). Run `gb-workbench init` first."
            )
        data = json.loads(cfg_path.read_text(encoding="utf-8"))
        return cls(
            workbench_root=root,
            base_lean_dir=Path(data["base_lean_dir"]),
            lean_bin=str(data["lean_bin"]),
            lake_bin=str(data["lake_bin"]),
            toolchain=str(data.get("toolchain", "")),
            mathlib_rev=str(data.get("mathlib_rev", "")),
            base_snapshot_id=str(data.get("base_snapshot_id", "")),
            lean_version_string=str(data.get("lean_version_string", "")),
            leanchecker_bin=str(data.get("leanchecker_bin", "")),
            leck_bin=str(data.get("leck_bin", "")),
            leck_worker_bin=str(data.get("leck_worker_bin", "")),
            fast_kernel_bin=str(data.get("fast_kernel_bin", "")),
            max_parallel=int(data.get("max_parallel", 4)),
            memory_limit_mb=int(data.get("memory_limit_mb", 16384)),
            allowed_axioms=[str(x) for x in data.get("allowed_axioms", ALLOWED_AXIOMS_DEFAULT)],
            packages=[PackageSpec.from_dict(p) for p in data.get("packages", [])],
            readback=ReadbackConfig.from_dict(data.get("readback")),
            created_at=str(data.get("created_at", "")),
        )

    def get_package(self, name: str) -> PackageSpec | None:
        for p in self.packages:
            if p.name == name:
                return p
        return None


def now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def resolve_base_lean_dir(base_path: Path) -> Path:
    """Accept either a repo root containing `lean/lean-toolchain` or the `lean/` dir itself."""
    p = base_path.expanduser().resolve()
    if (p / "lean-toolchain").is_file():
        return p
    if (p / "lean" / "lean-toolchain").is_file():
        return (p / "lean").resolve()
    raise FileNotFoundError(
        f"Could not find lean-toolchain in {p} or {p / 'lean'}. Pass --base pointing to your CI-aligned Lean project."
    )


def parse_lake_manifest(manifest_path: Path) -> tuple[str, dict[str, str]]:
    """Return (mathlib_rev, {pkg_name: rev}) from lake-manifest.json."""
    if not manifest_path.is_file():
        return "", {}
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return "", {}
    pkgs: dict[str, str] = {}
    mathlib_rev = ""
    for entry in data.get("packages", []):
        if not isinstance(entry, dict):
            continue
        name = str(entry.get("name", "")).strip()
        rev = str(entry.get("rev", "")).strip()
        if name:
            pkgs[name] = rev
            if name.lower() == "mathlib":
                mathlib_rev = rev
    return mathlib_rev, pkgs


def compute_base_snapshot_id(base_lean_dir: Path) -> str:
    """Deterministic SHA-256 fingerprint of pinned toolchain + manifest + lakefile."""
    h = hashlib.sha256()
    for fname in ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"):
        fp = base_lean_dir / fname
        if fp.is_file():
            h.update(fname.encode("utf-8") + b"\0" + fp.read_bytes() + b"\0")
    return h.hexdigest()


def _find_binary(name: str, search_dirs: list[Path], extra_candidates: list[Path] | None = None) -> str:
    for d in search_dirs:
        cand = d / name
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand.resolve())
    for cand in extra_candidates or []:
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand.resolve())
    found = shutil.which(name)
    return str(Path(found).resolve()) if found else ""


def detect_host_memory_mb() -> int:
    """Read host physical RAM in MiB on Linux (returns 0 if unavailable)."""
    meminfo = Path("/proc/meminfo")
    if not meminfo.is_file():
        return 0
    try:
        for line in meminfo.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("MemTotal:"):
                kib = int(line.split()[1])
                return max(0, kib // 1024)
    except (OSError, ValueError, IndexError):
        return 0
    return 0


def detect_toolchain_bins(
    base_lean_dir: Path,
    *,
    toolchain_bin_dir: Path | None = None,
    lean_bin: str | None = None,
    lake_bin: str | None = None,
    leck_bin: str | None = None,
    leck_worker_bin: str | None = None,
    fast_kernel_bin: str | None = None,
) -> dict[str, str]:
    """Auto-discover lean, lake, leanchecker, leck, leck-worker, and fast-lean-kernel binaries on Linux."""
    dirs: list[Path] = []
    if toolchain_bin_dir is not None:
        dirs.append(toolchain_bin_dir.expanduser().resolve())
    # Common Goldbach workspace layout: <workspace>/toolchain/bin alongside <workspace>/goldbach-proofs/lean
    for ancestor in (base_lean_dir.parent, base_lean_dir.parent.parent, base_lean_dir.parent.parent.parent):
        cand_dir = ancestor / "toolchain" / "bin"
        if cand_dir.is_dir():
            dirs.append(cand_dir.resolve())
    if os.environ.get("ELAN_HOME"):
        dirs.append(Path(os.environ["ELAN_HOME"]) / "bin")
    dirs.append(Path.home() / ".elan" / "bin")
    dirs.append(Path.home() / ".local" / "bin")
    dirs.append(Path("/opt/goldbach-ci/toolchains/lean-4.36.0/bin"))
    for p in sorted(Path("/opt/goldbach-ci/checker-releases").glob("*/bin")) if Path("/opt/goldbach-ci/checker-releases").is_dir() else []:
        dirs.append(p)

    # Deduplicate search dirs while preserving priority
    uniq_dirs: list[Path] = []
    seen: set[str] = set()
    for d in dirs:
        s = str(d)
        if s not in seen and d.is_dir():
            seen.add(s)
            uniq_dirs.append(d)

    resolved_lean = str(Path(lean_bin).expanduser().resolve()) if lean_bin else _find_binary("lean", uniq_dirs)
    resolved_lake = str(Path(lake_bin).expanduser().resolve()) if lake_bin else _find_binary("lake", uniq_dirs)
    resolved_leanchecker = _find_binary("leanchecker", uniq_dirs)
    resolved_leck = str(Path(leck_bin).expanduser().resolve()) if leck_bin else _find_binary("leck", uniq_dirs)

    worker_dirs = list(uniq_dirs)
    if resolved_leck:
        leck_parent = Path(resolved_leck).resolve().parent
        if leck_parent not in worker_dirs:
            worker_dirs.insert(0, leck_parent)
    resolved_leck_worker = (
        str(Path(leck_worker_bin).expanduser().resolve())
        if leck_worker_bin
        else _find_binary("leck-worker", worker_dirs)
    )

    flk_extras = [
        Path.home() / "fast-lean-kernel" / "target" / "release" / "fast-lean-kernel",
        Path("/usr/local/bin/fast-lean-kernel"),
    ]
    resolved_flk = (
        str(Path(fast_kernel_bin).expanduser().resolve())
        if fast_kernel_bin
        else _find_binary("fast-lean-kernel", uniq_dirs, extra_candidates=flk_extras)
    )
    return {
        "lean_bin": resolved_lean,
        "lake_bin": resolved_lake,
        "leanchecker_bin": resolved_leanchecker,
        "leck_bin": resolved_leck,
        "leck_worker_bin": resolved_leck_worker,
        "fast_kernel_bin": resolved_flk,
    }


def query_lean_version(lean_bin: str) -> str:
    if not lean_bin:
        return ""
    try:
        out = subprocess.check_output([lean_bin, "--version"], text=True, stderr=subprocess.STDOUT, timeout=15)
        return out.strip().splitlines()[0] if out.strip() else ""
    except (OSError, subprocess.SubprocessError):
        return ""


def query_lean_sysroot_libdir(lean_bin: str) -> Path | None:
    if not lean_bin:
        return None
    try:
        out = subprocess.check_output([lean_bin, "--print-libdir"], text=True, stderr=subprocess.DEVNULL, timeout=15)
        p = Path(out.strip())
        if p.is_dir():
            return p.resolve()
    except (OSError, subprocess.SubprocessError):
        pass
    # Fallback: <lean_bin>/../../lib/lean
    cand = Path(lean_bin).resolve().parent.parent / "lib" / "lean"
    return cand if cand.is_dir() else None


def discover_base_olean_dirs(base_lean_dir: Path, lean_bin: str = "") -> list[Path]:
    """Discover all prebuilt .olean search directories in the CI-aligned base project + sysroot."""
    dirs: list[Path] = []
    root_lib = base_lean_dir / ".lake" / "build" / "lib" / "lean"
    if root_lib.is_dir():
        dirs.append(root_lib.resolve())
    pkgs = base_lean_dir / ".lake" / "packages"
    if pkgs.is_dir():
        for p in sorted(pkgs.glob("*/.lake/build/lib/lean")):
            if p.is_dir():
                dirs.append(p.resolve())
    sysroot_lib = query_lean_sysroot_libdir(lean_bin)
    if sysroot_lib is not None:
        dirs.append(sysroot_lib)

    # Deduplicate preserving priority
    out: list[Path] = []
    seen: set[str] = set()
    for d in dirs:
        s = str(d)
        if s not in seen:
            seen.add(s)
            out.append(d)
    return out


def init_workbench(
    workbench_root: Path,
    base_path: Path,
    *,
    toolchain_bin_dir: Path | None = None,
    lean_bin: str | None = None,
    lake_bin: str | None = None,
    leck_bin: str | None = None,
    leck_worker_bin: str | None = None,
    fast_kernel_bin: str | None = None,
    max_parallel: int | None = None,
    memory_limit_mb: int | None = None,
) -> WorkbenchConfig:
    """Initialize a local B-end formalization workbench anchored to a CI-aligned Lean+Mathlib base."""
    root = workbench_root.expanduser().resolve()
    base_lean_dir = resolve_base_lean_dir(base_path)
    toolchain = (base_lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    mathlib_rev, _ = parse_lake_manifest(base_lean_dir / "lake-manifest.json")
    snapshot_id = compute_base_snapshot_id(base_lean_dir)

    bins = detect_toolchain_bins(
        base_lean_dir,
        toolchain_bin_dir=toolchain_bin_dir,
        lean_bin=lean_bin,
        lake_bin=lake_bin,
        leck_bin=leck_bin,
        leck_worker_bin=leck_worker_bin,
        fast_kernel_bin=fast_kernel_bin,
    )
    if not bins["lean_bin"]:
        raise RuntimeError(
            "Could not locate `lean` binary. Pass --toolchain-bin <dir> or add Lean 4 to PATH / ELAN_HOME."
        )

    lean_ver = query_lean_version(bins["lean_bin"])
    cpu_cnt = os.cpu_count() or 4
    host_mem_mb = detect_host_memory_mb()
    if memory_limit_mb is not None:
        eff_mem_mb = max(2048, int(memory_limit_mb))
    elif host_mem_mb > 0:
        eff_mem_mb = max(8192, min(int(host_mem_mb * 0.8), 65536))
    else:
        eff_mem_mb = 16384

    # Clamp default concurrency by both CPU and realistic Mathlib per-process RAM (~7 GiB)
    mem_safe_jobs = max(1, eff_mem_mb // 7168)
    eff_parallel = (
        max_parallel
        if max_parallel is not None
        else max(1, min(8, cpu_cnt // 2 or 1, mem_safe_jobs))
    )

    existing_packages: list[PackageSpec] = []
    existing_readback = ReadbackConfig()
    if (root / ".wb" / "workbench.json").is_file():
        old = WorkbenchConfig.load(root)
        existing_packages = old.packages
        existing_readback = old.readback

    cfg = WorkbenchConfig(
        workbench_root=root,
        base_lean_dir=base_lean_dir,
        lean_bin=bins["lean_bin"],
        lake_bin=bins["lake_bin"],
        toolchain=toolchain,
        mathlib_rev=mathlib_rev,
        base_snapshot_id=snapshot_id,
        lean_version_string=lean_ver,
        leanchecker_bin=bins["leanchecker_bin"],
        leck_bin=bins["leck_bin"],
        leck_worker_bin=bins["leck_worker_bin"],
        fast_kernel_bin=bins["fast_kernel_bin"],
        max_parallel=eff_parallel,
        memory_limit_mb=eff_mem_mb,
        packages=existing_packages,
        readback=existing_readback,
        created_at=now_iso(),
    )
    cfg.save()
    return cfg
