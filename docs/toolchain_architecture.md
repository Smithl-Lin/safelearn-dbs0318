# AI数学证明项目 — 工具集群架构 (Toolchain Architecture)

> 版本: 2.0 | 日期: 2026-03-11 | 框架: LAW 2
> v2.0变更: 扩展层新增 formal2informal-mcp + undermind-mcp；Track B工具映射

---

## 1. 架构总览：三层工具栈

```
┌─────────────────────────────────────────────────────────────────┐
│                     实验层 (Experimental)                        │
│   DeepSeek-Prover-V2 · 自研MCP工具 · AlphaProof-style MCTS     │
│   引入时机: L4+ (2027Q2+)                                       │
├─────────────────────────────────────────────────────────────────┤
│                     扩展层 (Extension)                           │
│   LeanCopilot · ReProver · LeanExplore · SampLe                 │
│   formal2informal-mcp · undermind-mcp                            │
│   引入时机: L2-NM2 (2026Q3-Q4)                                  │
├─────────────────────────────────────────────────────────────────┤
│                     核心层 (Core)                                │
│   Claude Code (CC) · Lean 4 + Mathlib · lean-lsp-mcp           │
│   引入时机: L1 (2026Q2, Day 1)                                  │
└─────────────────────────────────────────────────────────────────┘
```

### 1.1 核心层 (Core Layer) — L1起始

| 工具 | 角色 | 版本策略 |
|------|------|----------|
| **Claude Code (CC)** | 顶层编排器，LAW 2 REVIEWER/WORKER角色 | 跟随Anthropic发布 |
| **Lean 4** | 形式化证明语言与类型检查器 | Commit Hash锁定 (见§3) |
| **Mathlib4** | 数学库，提供定理/策略 | 与Lean 4同步锁定 |
| **lean-lsp-mcp** | MCP桥接Lean LSP，提供实时类型检查/补全 | 锁定至兼容版本 |

核心层工具**不可替换**，所有上层工具依赖此层运行。

### 1.2 扩展层 (Extension Layer) — L2-L3引入

| 工具 | 能力 | 引入Level | 对应Gate |
|------|------|-----------|----------|
| **LeanCopilot** | 基于LLM的策略建议与自动补全 | L2-01 | G1通过后 |
| **ReProver** | 前提检索 + 证明搜索 | L2-02 | G1通过后 |
| **LeanExplore** | Mathlib语义搜索，定理发现 | L2-01 | G1通过后 |
| **SampLe** | 采样式证明策略探索 | L3-01 | G2通过后 |
| **formal2informal-mcp** | Lean证明→英文论文叙事自动转换 | NM2 | G2通过后 |
| **undermind-mcp** | 文献深度搜索+逻辑漏洞检测(FALSIFIER) | NM3 | G_branch通过后 |

扩展层工具**可降级**：若工具故障，回退至核心层手动操作。

#### formal2informal-mcp (v2.0新增)
- **功能**: 输入Lean 4证明文件，输出符合NALAT协议的英文论文叙事段落
- **架构**: CC调用 → 解析Lean AST → 提取证明结构 → 生成叙事文本
- **引入时机**: NM2开始时（Track B论文产出加速器）
- **降级**: 手动撰写论文叙事

#### undermind-mcp (v2.0新增)
- **功能**: 深度文献搜索 + 逻辑一致性验证 + AI FALSIFIER角色
- **架构**: Undermind API / Semantic Scholar API → 文献检索 → 逻辑链验证
- **引入时机**: NM3（DBS模型需要对照已有文献的参数范围）
- **降级**: 手动文献检索 + PubMed/Google Scholar

#### rebuttal-gen (v3.0新增) — Lean错误→数学直觉解释
- **功能**: 将Lean tactic错误转化为审稿人风格的数学诊断
- **架构**: 核心层(lean-lsp-mcp)捕获错误 → CC以REVIEWER身份诊断 → 输出结构化解释
- **引入时机**: L2起 (与lean-lsp-mcp协同)
- **不是独立MCP工具**，而是CC的**行为规范** (见§2.5 Rebuttal生成规范)
- **降级**: CC直接输出原始Lean错误

### 1.3 实验层 (Experimental Layer) — L4+引入

| 工具 | 能力 | 引入Level | 状态 |
|------|------|-----------|------|
| **DeepSeek-Prover-V2** | 端到端LLM证明生成 | L4-01 | 待集成 |
| **自研MCP: proof-search-mcp** | MCTS证明树搜索 | L4-02 | 待开发 |
| **自研MCP: conjecture-gen-mcp** | 猜想生成与过滤 | L5-01 | 待开发 |

实验层工具**可移除**：不影响已完成Level的复现性。

---

## 2. MCP工具注册与管理

### 2.1 项目级MCP配置

文件: `.claude/mcp_config.json`

```json
{
  "mcpServers": {
    "lean-lsp-mcp": {
      "command": "npx",
      "args": ["lean-lsp-mcp", "--lake-path", "./src/lean4"],
      "layer": "core",
      "level_min": "L1",
      "health_check": "src/utils/mcp_registry/checks/check_lean_lsp.py"
    }
  }
}
```

### 2.2 工具注册表 (`tool_registry.toml`)

每个工具在注册表中声明元数据，用于：
- 自动化健康检查
- 依赖关系管理
- 版本兼容性验证

```toml
# src/utils/mcp_registry/registry.toml

[meta]
schema_version = "1.0"
project = "ai_math_proof"
last_updated = "2026-03-11"

[tools.lean4]
layer = "core"
type = "compiler"
version_lock = "commit"  # commit hash锁定
version = "leanprover/lean4:v4.16.0"
health_check = "checks/check_lean4.py"
level_min = "L1"
level_max = "L5"
required = true

[tools.mathlib4]
layer = "core"
type = "library"
version_lock = "commit"
version = "leanprover-community/mathlib4@abc1234"  # 替换为实际hash
health_check = "checks/check_mathlib.py"
level_min = "L1"
level_max = "L5"
required = true
depends_on = ["lean4"]

[tools.lean-lsp-mcp]
layer = "core"
type = "mcp_server"
version_lock = "semver"
version = ">=0.3.0"
health_check = "checks/check_lean_lsp.py"
level_min = "L1"
level_max = "L5"
required = true
depends_on = ["lean4"]

[tools.leancipilot]
layer = "extension"
type = "lean_plugin"
version_lock = "commit"
version = "lean-dojo/LeanCopilot@main"
health_check = "checks/check_leancipilot.py"
level_min = "L2"
level_max = "L5"
required = false
depends_on = ["lean4", "mathlib4"]
fallback = "manual_tactic"

[tools.reprover]
layer = "extension"
type = "proof_search"
version_lock = "commit"
version = "lean-dojo/ReProver@main"
health_check = "checks/check_reprover.py"
level_min = "L2"
level_max = "L5"
required = false
depends_on = ["lean4", "mathlib4"]
fallback = "manual_search"

[tools.leanexplore]
layer = "extension"
type = "search"
version_lock = "semver"
version = ">=1.0.0"
health_check = "checks/check_leanexplore.py"
level_min = "L2"
level_max = "L4"
required = false
fallback = "exact_search"

[tools.sample]
layer = "extension"
type = "proof_strategy"
version_lock = "commit"
version = "TBD"
health_check = "checks/check_sample.py"
level_min = "L3"
level_max = "L5"
required = false
fallback = "manual_strategy"

[tools.deepseek-prover-v2]
layer = "experimental"
type = "llm_prover"
version_lock = "api"
version = "deepseek-prover-v2-latest"
health_check = "checks/check_deepseek.py"
level_min = "L4"
level_max = "L5"
required = false
fallback = "cc_prover"

[tools.proof-search-mcp]
layer = "experimental"
type = "mcp_server"
version_lock = "commit"
version = "local:src/mcp/proof_search"
health_check = "checks/check_proof_search.py"
level_min = "L4"
level_max = "L5"
required = false
fallback = "manual_search"

[tools.conjecture-gen-mcp]
layer = "experimental"
type = "mcp_server"
version_lock = "commit"
version = "local:src/mcp/conjecture_gen"
health_check = "checks/check_conjecture_gen.py"
level_min = "L5"
level_max = "L5"
required = false
fallback = "manual_conjecture"
```

### 2.3 新工具注册流程

```
1. 编写工具配置 → registry.toml 新增 [tools.xxx] 段
2. 编写健康检查 → checks/check_xxx.py
3. 运行验证 → python validate.py --tool xxx
4. 集成测试 → 在对应Level的最简任务上端到端验证
5. 更新mcp_config.json（若为MCP工具）
6. 提交变更 → 记录引入原因和兼容性说明
```

### 2.4 健康检查规范

每个健康检查脚本必须：
- 返回 exit code 0 (健康) 或 1 (异常)
- 输出JSON格式状态报告
- 在30秒内完成

```python
# 健康检查输出格式
{
    "tool": "lean4",
    "status": "healthy",  # healthy | degraded | unavailable
    "version": "4.16.0",
    "details": "lean --version OK, lake build OK",
    "timestamp": "2026-03-11T10:00:00Z"
}
```

---

## 3. 版本管理策略

### 3.1 锁定机制

| 工具类型 | 锁定方式 | 文件 |
|----------|----------|------|
| Lean 4 | `lean-toolchain` 文件 | `src/lean4/lean-toolchain` |
| Mathlib4 | `lakefile.toml` 中的commit hash | `src/lean4/lakefile.toml` |
| MCP工具 | `registry.toml` 版本字段 | `src/utils/mcp_registry/registry.toml` |
| Python依赖 | `requirements.txt` + pip freeze | `requirements.txt` |

### 3.2 升级窗口

- **季度升级窗口**: 每季度末(Q1末=3月, Q2末=6月, ...)检查Lean/Mathlib新版本
- **升级流程**:
  1. 创建升级分支 `upgrade/YYYY-QN`
  2. 更新 `lean-toolchain` 和 `lakefile.toml`
  3. 运行全量 `lake build` + 所有已完成Level的验证
  4. 修复breaking changes
  5. 更新 `registry.toml` 版本记录
  6. 合并主分支

### 3.3 紧急补丁

仅在以下情况允许窗口外升级：
- 安全漏洞
- 当前Level必需的Mathlib定理在新版本中修复
- MCP工具关键bug修复

---

## 4. 工具-Level交叉矩阵

| 工具 | L1 | L2 | L3 | L4 | L5 |
|------|:--:|:--:|:--:|:--:|:--:|
| CC (Claude Code) | ● | ● | ● | ● | ● |
| Lean 4 + Mathlib | ● | ● | ● | ● | ● |
| lean-lsp-mcp | ● | ● | ● | ● | ● |
| LeanCopilot | | ● | ● | ● | ● |
| ReProver | | ● | ● | ● | ● |
| LeanExplore | | ● | ● | ● | |
| SampLe | | | ● | ● | ● |
| DeepSeek-Prover-V2 | | | | ● | ● |
| proof-search-mcp | | | | ● | ● |
| conjecture-gen-mcp | | | | | ● |

**图例**: ● = 该Level可使用

---

## 5. 故障处理与降级

### 5.1 降级矩阵

| 故障工具 | 降级方案 | 影响范围 |
|----------|----------|----------|
| lean-lsp-mcp | 直接调用 `lean --run` 进行类型检查 | 开发效率降低，功能不受影响 |
| LeanCopilot | CC手动编写策略 | L2+任务耗时增加 |
| ReProver | Mathlib `exact?` / `apply?` 策略 | 前提搜索变慢 |
| LeanExplore | Mathlib文档 + `#check` 手动搜索 | 定理发现效率降低 |
| DeepSeek-Prover-V2 | CC + ReProver组合 | L4+任务难度增加 |

### 5.2 工具恢复SOP

```
1. 运行健康检查 → python validate.py --tool <name>
2. 检查日志 → reports/tool_health_<date>.json
3. 尝试重启 → 重新初始化MCP服务器
4. 版本回退 → 切换至上一个已知良好版本
5. 降级运行 → 使用fallback方案继续任务
6. 记录事件 → 更新reports/incidents.md
```

---

## 6. 未来扩展预留

### 6.1 计划中的自研MCP工具

| MCP工具 | 功能 | 预计开发时间 |
|---------|------|-------------|
| `proof-search-mcp` | MCTS证明树搜索，与CC协同探索证明空间 | 2027Q1 |
| `conjecture-gen-mcp` | 基于模式识别的猜想生成与Lean验证 | 2027Q3 |
| `math-kg-mcp` | 数学知识图谱查询，辅助定理关联发现 | 2027Q4 |

### 6.2 第三方工具监控列表

持续关注但尚未纳入的工具：
- **LEGO-Prover**: 模块化证明生成
- **Pantograph**: Lean 4交互式证明环境
- **InternLM-Math**: 数学推理专用LLM
- 每季度升级窗口时评估是否纳入

---

## 7. Rebuttal生成规范 (v3.0新增)

### 7.1 设计理念

当Lean `#check` 或 tactic 失败时，CC不应仅输出原始错误信息，而应以**审稿人(REVIEWER)**身份提供数学层面的诊断。

**反模式** (当前):
```
Error: tactic 'simp' failed, no progress
```

**期望模式** (rebuttal-gen):
```
REVIEWER诊断:
  错误: simp 无法关闭目标 `g₁ * h₁ = g₂ * h₂`
  数学原因: 此等式涉及两个不同陪集代表元的乘积，
    simp 无法自动处理因为它不知道 h₁, h₂ ∈ H 的信息。
  逻辑漏洞: 当前证明隐式假设了 g₁H = g₂H，
    但未使用陪集相等条件 g₁⁻¹g₂ ∈ H。
  建议修正:
    1. 添加 `have h_eq := left_coset_eq_iff ...`
    2. 使用 `rw` 替代 `simp`，显式改写
    3. 考虑目标是否需要正规子群 (Normal Subgroup) 条件
```

### 7.2 诊断模板

每次tactic失败时，CC按以下模板生成诊断:

```
REVIEWER诊断:
  ① 错误类型: [type_mismatch | tactic_failed | unknown_identifier | timeout]
  ② 当前目标: [Lean goal state]
  ③ 数学解读: [用自然语言解释目标的数学含义]
  ④ 失败原因: [为什么该策略无法关闭此目标 — 数学层面]
  ⑤ 逻辑漏洞: [证明路径中遗漏了什么数学事实]
  ⑥ 修正建议: [具体的策略/引理替换方案]
  ⑦ 类比解释: [若适用，给出类似成功案例的对比]
```

### 7.3 常见错误→数学诊断映射

| Lean错误 | 数学诊断 | 常见遗漏 |
|----------|----------|----------|
| `simp failed, no progress` | 目标中有非trivial等式，需要领域知识 | 缺少关键 `rw` 步骤 |
| `type mismatch: ℕ vs ℤ` | 自然数与整数域的混用 | 缺少 `↑(cast)` 或 `Int.ofNat` |
| `unknown identifier 'xxx'` | 引理名可能在不同Mathlib版本中更改 | 需要 `exact?` 搜索 |
| `tactic 'exact' failed` | 提供的证据类型与目标不匹配 | 可能需要 `.symm` 或额外引理 |
| `unsolved goals` after `induction` | 归纳步骤的假设不够强 | 可能需要强归纳或辅助引理 |
| `apply ... failed` | 引理的前提条件未被满足 | 缺少中间 `have` 步骤 |
| `invalid field notation` | 结构体/类型类的字段访问方式错误 | Subgroup vs Subgroup.carrier 混淆 |

### 7.4 神经科学特化诊断

针对Track B任务，增加领域特化诊断:

| 场景 | 诊断扩展 |
|------|----------|
| ODE稳定性证明失败 | "Lyapunov函数的导数条件未满足——检查V'(x)是否在整个区域上为负定" |
| 参数约束验证失败 | "安全边界的不等式方向可能反了——Shannon limit要求Q/phase ≤ k·√(pw)，注意单位" |
| 等变性证明失败 | "群作用的同态条件 f∘σ = σ∘f 需要对所有σ∈G成立，不仅是生成元" |

### 7.5 触发条件

rebuttal-gen在以下场景自动触发:
1. lean-lsp-mcp返回tactic错误
2. `lake build` 编译失败
3. CC生成的Lean代码被类型检查器拒绝
4. REVIEWER评审发现逻辑跳跃

**不触发**: 健康检查、版本管理等非证明场景。

---

*本文档随项目演进持续更新。每次工具变更需同步更新此文档和 `registry.toml`。*
