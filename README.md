# Goldbach Local Formalization Workbench (`gb-workbench`)

> **面向 B 端本地 / 内网 Linux 环境的 Lean 4 形式化工作台与多数学依赖库一键合并工作流**  
> 严格对齐 [Goldbach Elastic CI v4](https://github.com/Goldbach-Proofs/goldbach-ci)（Lean `v4.36.0` + 钉死版本 Mathlib）· **零第三方 Python 依赖** · **零 Docker / 零 Root / 零 AI 强绑定** · **100% 离线可运行**

---

## 核心解决什么问题？

在数学形式化工程实践中，团队往往已经把多个数学库和论文工程对齐到了 CI 同款 Lean + Mathlib 版本（例如 `goldbach-proofs`、`goldbach-grh-circle-toolkit`、`weak_goldbach_grt` 等），但落地到 B 端课题组/研究团队本地机器时，最卡脖子的是：

1. **多库合并与互引繁琐**：纯 `lean/` 目录项目与 Lake 仓库混杂，想在论文 B 中 `import` 依赖库 A 的引理，往往要手动写脚本、拼 `LEAN_PATH` 或被迫重编 Mathlib。
2. **缺乏全局依赖图与确定性验收**：谁依赖了谁、哪些模块还有 `sorry`、有没有混入 `native_decide` / 非标准公理、每个主定理背后展开了哪些非 Mathlib 自定义定义，缺乏直观工作台。
3. **不想强绑定昂贵的 AI Agent**：核心工作流必须支持纯人类数学家（VS Code + 离线工作台）与确定性内核校验独立闭环，AI 仅作为可选外挂。

**`goldbach-workbench`** 通过一套零依赖纯 Python 3.10+ 工具链 + 离线 Web 工作台，一次性打通：
- **一键导入与合并（`import`）**：同时支持标准 Lake 仓库（`lakefile.toml` / `lakefile.lean`）、纯 `lean/` 源码目录与 Git URL；自动校验 `lean-toolchain` & `lake-manifest.json` Mathlib commit 对齐、拦截模块命名空间冲突与循环依赖。
- **零重编共享 Mathlib + 自动同步 VS Code 工作区（`workspace/`）**：直接复用 CI 基座已编译的 Mathlib `.olean` 缓存，自动生成统一 `workspace/lakefile.toml`、`.vscode/settings.json` 与 `activate-env.sh`，在 VS Code 中打开即可直接 `import` 全部已合并引理。
- **对齐 Goldbach CI v4 的纯 `lean` 并发 DAG 编译器（`build`）**：支持内容寻址 `.olean`/`.ilean` 缓存（`0ms` 硬链接复用）、自适应 OOM 并发降阶（`8j2t → 4j2t → 2j2t → 2j1t → 1j1t`）与 `os.wait4` 精确峰值 RSS 统计。
- **0-AI 确定性审计引擎（`audit` / `slice`）**：权威 `#print axioms` 白名单审计（仅允许 `propext`、`Classical.choice`、`Quot.sound`）+ 可选独立内核复检（`leanchecker` / `fast-lean-kernel`）+ 传递状态传播（`PROVED` / `CONDITIONAL` / `OPEN_SORRY` / `AXIOM_VIOLATION`）+ 非 Mathlib 自定义定义自包含展开切片。
- **论文脚手架 & 最小传递闭包裁剪导出（`new-paper` / `export`）**：新建论文自动挂载已合并依赖；交付甲方或推送 CI 时自动计算目标模块的**最小上游依赖闭包**，导出自包含 `.tar.gz` + `MANIFEST.json` + 独立离线 `verify_bundle.py`。
- **可选盲审自然语言读回（默认关闭）**：若 B 端用户希望启用盲读回，可在 `.wb/workbench.json` 填入自己的内网 Ollama 或 OpenAI 兼容接口（严禁传入原论文文本）。

---

## 环境要求（Linux 优先，兼容未来 WSL2）

- **操作系统**：Linux `x86_64` / `arm64`（Ubuntu 22.04+、Debian 12+、Rocky/CentOS 9+；同样兼容 WSL2 Ubuntu）
- **Python**：系统自带 `python3 >= 3.10`（**无需 `pip install`、无需 `uv`、无需 Node.js、无需 Docker、无需 `root`**）
- **Lean 基座**：一份已对齐 CI 版本的 Lean 4 + 预编译 Mathlib `.lake` 目录（如 `goldbach-proofs/lean`）与对应 `lean` 工具链

---

## 5 分钟快速上手

### 1. 初始化工作台 & 环境体检

```bash
# 方式 A：使用 Linux 一键脚本（自动体检并软链 ~/.local/bin/gb-workbench）
bash scripts/install-linux.sh \
  --base /path/to/goldbach-proofs/lean \
  --toolchain-bin /path/to/toolchain/bin \
  --dir ~/my-math-workbench

# 方式 B：直接运行仓库可执行入口（免安装）
./bin/gb-workbench init \
  --dir ~/my-math-workbench \
  --base /path/to/goldbach-proofs/lean \
  --toolchain-bin /path/to/toolchain/bin

./bin/gb-workbench doctor --dir ~/my-math-workbench
```

### 2. 导入并合并已有数学工程

```bash
# 导入纯 lean/ 目录数学工程（如 goldbach-grh-circle-toolkit）
gb-workbench import /path/to/goldbach-grh-circle-toolkit \
  --dir ~/my-math-workbench \
  --name circle-toolkit \
  --only-root GoldbachCircleToolkit

# 导入其他对齐 CI 的 Lake 仓库或 Git URL
gb-workbench import /path/to/another-math-repo --dir ~/my-math-workbench
gb-workbench list --dir ~/my-math-workbench
```

### 3. 新建论文并引用已合并引理

```bash
# 自动创建 papers/my-paper/ 并同步 workspace/ 供 VS Code 直接打开
gb-workbench new-paper my-paper \
  --dir ~/my-math-workbench \
  --root MyPaper \
  --import GoldbachCircleToolkit.GreedyHittingSet

# 打开 VS Code 直接编写（完整 Mathlib + 已合并库自动补全与 Infoview，零 AI 依赖）
code ~/my-math-workbench/workspace

# 或在终端激活统一 Lean 环境
source ~/my-math-workbench/workspace/activate-env.sh
```

### 4. 并发构建、公理审计与独立内核复检

```bash
# 动态 DAG 并发编译（自动命中内容寻址 .olean 缓存）
gb-workbench build --dir ~/my-math-workbench

# 权威 #print axioms 审计 + 可选独立 leanchecker / fast-lean-kernel 复检
gb-workbench audit --dir ~/my-math-workbench --kernel leanchecker

# 0-AI 极速引理检索（多关键词 AND 匹配名称/签名/docstring）
gb-workbench search "Finset Disjoint" --dir ~/my-math-workbench

# 导出某模块的确定性自包含审计切片（完整展开非 Mathlib 自定义定义）
gb-workbench slice MyPaper.Main --dir ~/my-math-workbench
```

### 5. 按最小传递依赖闭包裁剪导出（交付 / 审稿 / 对接 CI）

```bash
# 只打包 MyPaper.Main 实际依赖的上游模块（排除同工作台无关模块与含 sorry 的草稿）
gb-workbench export MyPaper.Main \
  --dir ~/my-math-workbench \
  --out ./my-paper-release.tar.gz

# 在任意对齐基线的 Linux 机器上离线复验导出包：
tar -xzf my-paper-release.tar.gz
python3 my-paper-release/verify_bundle.py \
  --base /path/to/goldbach-proofs/lean \
  --lean /path/to/toolchain/bin/lean
```

### 6. 启动本地离线 Web 工作台

```bash
gb-workbench serve --dir ~/my-math-workbench --host 127.0.0.1 --port 8765
# 浏览器打开 http://127.0.0.1:8765/
```

Web 工作台内置 5 个面板（单文件离线 HTML，无外网 CDN 依赖）：
1. **依赖库导入与合并**：可视化导入/移除工程、对齐徽章、一键复制 VS Code 工作区路径。
2. **跨库依赖图（DAG）**：纯 SVG 拓扑分层图，区分状态色块与跨库依赖虚线，点击节点右侧直出 0-AI 自包含审计切片。
3. **引理与声明检索**：毫秒级多词检索、公理状态、Nat 截断减法红旗提示、一键复制 `import`。
4. **新建论文 & 裁剪导出**：表单化生成论文工程、勾选目标模块一键导出最小闭包包。
5. **构建与审计日志**：后台异步构建/审计的实时日志与统计摘要。

---

## 目录结构

```text
goldbach-workbench/
├── bin/gb-workbench                # 免安装直接可执行入口
├── pyproject.toml                  # 零第三方运行时依赖（Python >= 3.10）
├── scripts/
│   ├── install-linux.sh            # Linux B 端一键初始化与环境体检脚本
│   └── smoke-demo.sh               # 端到端演练脚本（含真实 Lean 编译与离线包复验）
├── src/goldbach_workbench/
│   ├── config.py                   # 配置管理、工具链与验证器自动探测、CI 基线指纹
│   ├── scanner.py                  # Lean 4 源码解析器（嵌套注释/docstring/命名空间/静态红旗）
│   ├── merger.py                   # 多库导入合并、CI 对齐检查、冲突/环检测、VS Code/Lake 同步
│   ├── compiler.py                 # 纯 lean 动态 DAG 并发编译器、内容寻址缓存、OOM 降阶
│   ├── auditor.py                  # #print axioms 审计、独立内核复检、自包含切片、可选盲读回
│   ├── catalog.py                  # SQLite WAL 持久化目录与多词精确检索
│   ├── exporter.py                 # 论文脚手架与最小传递闭包打包导出器（含 verify_bundle.py）
│   ├── server.py                   # 零依赖本地 HTTP 服务与异步任务管理
│   ├── cli.py                      # 完整 CLI 子命令入口
│   └── web/index.html              # 单文件离线 Web 工作台前端
└── tests/
    ├── test_scanner_and_merger.py  # 单元测试（扫描、对齐、冲突、环检测、缓存键）
    └── test_e2e_lean4.py           # 真实 Lean 4.36.0 + Mathlib + GoldbachCircleToolkit 端到端测试
```

---

## 后续 WSL2 适配路线（规划说明）

当前优先打磨纯 Linux 体验；因为本仓库全程采用**无 root / 无 systemd 强绑定 / 零 Docker / 零外部 pip 依赖**设计，未来扩展 Windows 用户走 **WSL2（Ubuntu）** 几乎零代码改动：
- 仅需将工作台目录置于 WSL2 Linux 原生文件系统（如 `~/workbench`，避免 `/mnt/c` 跨文件系统 I/O 降速）；
- Windows 端 VS Code 安装官方 **WSL 扩展 + Lean 4 扩展**，直接 `code ~/workbench/workspace` 即可原生联动。
