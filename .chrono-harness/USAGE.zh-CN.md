# chrono-harness-instructions 使用说明

[English](USAGE.md) · [产品手册](../README.zh-CN.md) · [贡献约定](../docs/contributing.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

本仓维护基础 agent 指令、按规则 ID 选择的协议和 chrono-instructions 生成工具。

开发分支为 `dev`。日常 PR 合入开发分支，项目保留 `main` 作为稳定分支。本仓按[预览晋升流程](../README.zh-CN.md#发布本仓二进制)发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。每次普通安装为所选 Chrono 命令解析各自最新的公开正式版。[模板答案](template-answers.yml) 选择默认通道，按工具指定的 `tool_versions`（stable、preview 或精确标签） 要与[安装请求](installer/request.json) 同步。请求单独固定 Host Release 解析器及两个平台的摘要。Rust 与 Verus 仍按固定版本配对。

临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 选择各工具的最新预览版。也可将 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 使用相同规则。

在 `.chrono-harness/state/tool-selection/versions.toml` 核对所选版本和平台摘要。安装后由本次选中的 Instructions 读取已发布规则，刷新英文指南。可用 `rules --host-root . --trace` 和追加 `--embedded` 的结果对照发布规则与内置目录。检查快照前将刷新的指南纳入候选提交。

本地检查器通过[组件安装入口](ci/install.sh)，从当前检出的 mise 选择中绑定[登记命令](ci/component.json)。GitHub Actions 使用[固定 Action](ci/fixed-components/action.yml) 的指定输出，其余工具读取[基础配方](../.config/mise/conf.d/chrono-harness.toml)。Action 版本由依赖更新 PR 单独调整。

完整规则和本仓开发步骤见[中文指南](../CLAUDE.zh-CN.md)。

需要核对指定候选时，运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。若 PR 工具在结果中附带相关提醒，按需跟进或交接。

## 本仓验证

产品位于 [`crates/instructions`](../crates/instructions)。默认指令登记在 [`assets/instructions`](../assets/instructions)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。

## 选择语言

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

按正常安装流程刷新指南，用 `mise exec -- chrono-instructions rules --host-root . --trace` 核对语言及受管块是否为 `current`。单次命令可设置 `CHRONO_INSTRUCTIONS_LOCALE=zh-CN` 或 `en`，不会修改模板答案。

## 工作树自动维护

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。
