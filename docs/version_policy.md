# AI数学证明项目 — 版本管理策略 (Version Policy)

> 版本: 1.0 | 日期: 2026-03-11

---

## 1. 锁定机制

| 组件 | 锁定方式 | 锁定文件 | 当前版本 |
|------|----------|----------|----------|
| Lean 4 | `lean-toolchain` | `src/lean4/lean-toolchain` | `leanprover/lean4:v4.16.0` |
| Mathlib4 | lakefile.toml git tag | `src/lean4/lakefile.toml` | `v4.16.0` |
| lean-lsp-mcp | semver范围 | `src/utils/mcp_registry/registry.toml` | `>=0.3.0` |
| Python依赖 | pip freeze | `requirements.txt` | (待初始化) |
| Node.js工具 | package-lock.json | (待初始化) | — |

## 2. 升级窗口

- **季度升级**: 每季度末（3月/6月/9月/12月）
- **流程**:
  1. 检查Lean 4/Mathlib4新版本
  2. 创建分支 `upgrade/YYYY-QN`
  3. 更新版本锁定文件
  4. 运行 `lake build` + 全量验证
  5. 修复breaking changes
  6. 合并主分支

## 3. 紧急补丁

窗口外升级仅限：
- 安全漏洞修复
- 阻塞当前Level的关键bug
- Mathlib中缺失定理的新版补充

## 4. 版本变更日志

| 日期 | 组件 | 旧版本 | 新版本 | 原因 |
|------|------|--------|--------|------|
| 2026-03-11 | 全部 | — | 初始版本 | 项目初始化 |
