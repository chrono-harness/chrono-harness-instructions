# GitHub 贡献约定

[English](contributing.md)

先读目标仓库的 `AGENTS.md`，确认工作入口、检查和目标分支。选择 `collaboration.github-contribution` 的宿主采用本页的 Issue、工作分支和 PR 约定。宿主在自己的协作说明中登记实际分支、启用的标签、必需检查、合并方式、发布和跨仓协调入口。

Issue 和 PR 的描述以读者能理解为准。直接写问题、期望结果或改动影响。正文不记操作流水账，禁止粘贴代码、大段日志或大量数据。需要核实时链接到具体文件、差异、检查或附件。

## Issue

用一句话描述可观察的问题或想要的结果，例如「PR 进入冲突后立即返回」。创建前搜索同仓的开放和已关闭事项。需要多个 PR 或后续跟踪时开 Issue。采用方可在自己的仓库单独跟踪版本升级。一次 PR 即可验收的小改动可以直接提交。

拆分工作时，写清每位贡献者可以独立验收和交付的结果。若两项改动必须一起交付，说明分开后哪项结果无法验证。即使同一 Issue 要提交多个 PR，也要按每次交付分别[选择分支](#工作分支)。

每个 agent 开始处理某个 Issue 时，立即在该 Issue 的讨论区留一条简短评论，用一两句话说明自己接手的具体工作。多个 agent 参与同一事项时，各自写明负责哪项交付或验收。例如「我接手 Linux ARM64 的安装验收，会把结果贴回这里。」宿主启用工作事件署名时，在这条留言末尾附上 `task` / `started` 事件。

普通 Issue 按主要诉求选择一个主标签。网页使用宿主的分类表单，CLI 用 `gh issue create --label <主标签>`，API 设置 `labels`。改变分类时只更换主标签，保留其他有效标签。

| 主标签 | 适用情形 | 正文应提供的信息 |
| --- | --- | --- |
| `bug` | 已有行为偏离预期 | 版本或 SHA、复现步骤、预期与实际结果、原始失败链接 |
| `enhancement` | 新能力、行为改进、工程任务或跨仓路线图 | 使用方、交付物、依赖和验收条件 |
| `documentation` | 指南、示例或参考文档 | 哪位读者在哪一步遇到困难，读完应能完成什么 |
| `question` | 用法或行为有待解释 | 目标、所用版本、已试方法、具体问题 |

新功能（feature）、路线图（roadmap）、工程任务和缺陷修复等研发 Issue 的正文必须包含验收清单。通过网页、CLI 或 API 创建时，每个可观察的验收结果单独写成一个未勾选的 GitHub 任务项（`- [ ]`），至少一项。维护者验证该结果后在原正文勾选对应项（`- [x]`）。跨仓路线图可以在验收项中链接负责仓的交付证据。例如：

```markdown
- [ ] 从模板新建仓库后，贡献者能在功能 Issue 表单中逐项填写验收条件。
- [ ] 提交该 Issue 后，维护者能单独勾选已验证的一项，其余项仍待验收。
```

采用额外标签的仓库可用 `accessibility` 标出无障碍影响，`help wanted` 表示可领取，`good first issue` 表示任务边界清楚且附有入门指引。标 `duplicate` 时链接原事项；标 `invalid` 或 `wontfix` 时说明判定或取舍。开放、关闭和关闭原因使用 GitHub 原生状态，排期使用 Milestone。需要说明先后关系时，在正文写明阻塞事项。自动化产生的专用故障单依照发布者的约定维护。

### 在下游发现上游问题

处理下游任务时，默认只修复已证实的上游缺陷。改动上游模板、工具或库前，写明受影响的版本、既有约定、预期和实际结果，用原始失败或最小反例说明原因在上游。证据不足时保留未知，不改上游。

例如，工具承诺接受某个字段却拒绝了符合约定的输入，可以修复。工具按约定拒绝未知字段，下游希望支持新字段，属于新增功能。即使有写权限或任务标为 hotfix，新增上游功能也须获得用户对该功能的显式授权。只在授权范围内实施。下游专属概念、配置和业务规则始终留在下游。

让上游维护者无需下游仓库就能复现。例如，假设第 2 版约定接受非负计数，却拒绝零。在上游 Issue 或 PR 写明版本和约定，给出输入 `{"count":0}`、预期成功和实际报错。原项目的路径、配置、日志和业务映射留在下游。下游改名后，上游代码、文档和测试都应保持不变。

能提交修复时，只做恢复约定行为所需的最小改动，验证独立用例后按上游的贡献流程提 PR。通过 fork 提交 PR 也是一种可用的修复途径。在下游用修复版本复验原操作。

缺少提交修复的权限时，在上游新建或复用报告同一问题的 Issue，写明受影响的版本和复现方式。在发现问题的本仓也新建或复用跟踪 Issue，链接上游 Issue，说明本仓哪个操作受影响、怎样验证恢复。例如，上游已修复安装器时，在本仓用修复版本重新执行原先失败的安装步骤，将结果记入跟踪 Issue。

<a id="issue-ascii-diagrams"></a>
### 研发事项关系图

研发 Issue 默认用详细的 ASCII 关系图回答一个具体问题。先写出接手者要回答的问题，再选出解释它需要的参与者、数据和判断。路线图可用子 Issue 编号标出谁提供哪项交付、哪项验收依赖它。只有一句话就能说清且没有关系需要解释的事项可用文字。

例如，为什么本次 PR 可以使用刚生成的成本报告，却会拒绝上一次 PR 留下的报告？

```text
[Git: base + candidate] -- changed paths --> [FILEMAP: select affected operations]
                                                    |
                                                    | message.txt -> test:example
                                                    v
                                             [cost: produce report]
                                                    |
                                                    | report (base, candidate, paths)
                                                    v
[current PR] -- expected base, candidate, paths --> [mixed: validate report]
                                                      |
                                                      +-- same commits, paths covered --> accept
                                                      +-- previous candidate -----------> reject as stale
                                                      +-- changed path missing ---------> reject as incomplete
```

沿图读一次旧报告的去向。报告由 `cost` 产生，`mixed` 从本次 PR 取得预期提交并比较报告中的候选。上一次的候选走向 `reject as stale`。验收时把旧报告交给同一入口，即可观察它被拒绝。示例仓 PR 也记录了覆盖变更路径的报告被接受、漏掉路径的报告被拒绝的结果。[示例仓的实际输入和结果](https://github.com/chrono-harness/chrono-harness-example/pull/41)

## 工作分支

创建工作树前，先明确本次 PR 要交付什么。跨仓路线图中的各项交付分别判断，不沿用父任务的分支选择。从宿主登记的最新开发分支创建短期分支。两类分支都要完成宿主登记的必需检查。

- 涉及稳定性、规则或门控改动，或多项变更必须一起验证时，先在新建的 `integration/` 分支验证。指出改变的约束或判定条件，或说明分开交付会导致哪项验证失败。
- 其余可独立验收和交付的单项功能、修复或文档默认用 `feature/`。例如，修正检查工具的提示，判定结果保持不变。例行测试或证明本身不构成集成理由。

范围变化时重新判断。若修复提示时还要修改拒绝条件，把相关改动转到新建的 `integration/` 分支。反过来，若接入门控时发现测试收集输出的方式可以单独修复，保留原候选和失败证据。在断言、检查和判定不变的前提下，用单独的 `feature/` 分支交付修复。提 PR 前对照实际改动复核交付范围。

用小写英文短语描述交付，词间使用一个连字符，词中可以有数字。有本仓 Issue 时，在短语前放正整数编号。同仓并行处理同一 Issue 时分别说明各自的交付。

| 场景 | 示例 |
| --- | --- |
| 为本仓 Issue #42 修复冲突返回 | `feature/42-report-pr-conflicts` |
| 为同一 Issue 验证合并流程 | `integration/42-check-merge-flow` |
| 一次可验收的独立文档改动 | `feature/document-release-tags` |

普通工作分支使用以下正则整串匹配。跨仓 Issue 的编号放在 PR 正文中，以完整仓库名引用。长期分支、发布分支和宿主登记的其他专用分支按负责仓的配置命名。

```regex
^(feature|integration)/([1-9][0-9]*-)?[a-z][a-z0-9]*(-[a-z0-9]+)*$
```

## PR 和交付

1. **提交与 PR 标题。** 人工编写的提交和 PR 使用 `type(scope): 结果`。scope 可省略，有多个组件时填写受影响的组件名。type 选 `feat`、`fix`、`docs`、`refactor`、`perf`、`test`、`build`、`ci`、`chore` 或 `revert`。提交分别描述各自的改动，PR 概括合入后的结果。使用 squash 合并时，以 PR 标题作为合并后提交的标题。[Conventional Commits 1.0.0](https://www.conventionalcommits.org/zh-hans/v1.0.0/)
2. **正文。** 在比较页网址加 `?template=PULL_REQUEST_TEMPLATE.zh-CN.md` 可选用[中文模板](../.github/PULL_REQUEST_TEMPLATE/PULL_REQUEST_TEMPLATE.zh-CN.md)，默认使用[英文模板](../.github/PULL_REQUEST_TEMPLATE.md)。 概括改动及对使用方的影响。有关联 Issue 或检查结果时附链接，仍待验收时说明缺哪项结果。宿主启用独立的 `collaboration.github-agent-identity` 规则时，执行操作的 agent 依其约定追加实际事件。[GitHub 工作事件](../README.zh-CN.md#github-工作事件)
3. **关联与关闭。** 跟踪进展用 `Refs #42`，跨仓用 `Refs owner/repo#42`。合入默认分支即可满足该 Issue 全部验收时，可使用 `Closes #42` 或 `Closes owner/repo#42`。先进入 integration 的阶段 PR 使用 `Refs`。若验收还需要本仓发布或落地 CI，也用 `Refs`，在 Issue 中写明剩余条件和下一步。
4. **合入。** 按负责仓登记的目标和检查合入。采用分阶段集成时，先进入该 integration，验收后由 integration 向开发分支提 PR。独立 PR 可并行验收。head 更新后按新 SHA 核对。遇到冲突时解决冲突并验证受影响范围。
5. **交付。** 记录合并 SHA、实际落地检查和本仓公开发行证据。采用方自行选择版本、安排升级并核对实际安装结果。等待 PR、push 或 CI 时使用完成事件，终态后核对原运行。验证完成后按宿主生命周期清理已交付的短期分支和工作树。

负责交付的 agent 在报告完工前逐个核对本次工作对应的 Issue。每个 Issue 按自己的验收清单判断，包括跨仓子事项和父路线图各自的目标。最后一项通过时，立即在原 Issue 勾选已验收项、附上证据并查看 GitHub 的实际状态。若仍为 `OPEN`，以“已完成”关闭并确认状态为 `CLOSED`。例如，子事项要求修复合入，父路线图还要求发布本仓的正式版。合入后可以关闭已验收的子事项，在父路线图记录待发的版本和下一步。

例如，Issue #42 要求「PR 进入冲突后立即返回」。从最新开发分支创建 `feature/42-report-pr-conflicts`，修复提交写 `fix(pr): 冲突时立即结束等待`，补测写 `test(pr): 覆盖冲突退出状态`。向开发分支提 PR 时，用修复结果作标题，在正文写 `Refs #42` 并说明实际退出状态。

破坏公共接口的改动可用任意 type，在冒号前加 `!` 或在提交页脚写 `BREAKING CHANGE: 影响与迁移方法`。例如 `feat(cli)!: 移除 --json 参数`，正文说明调用方应改用哪个参数。维护者按整个候选对已发布公共接口的影响选择版本。Chrono Harness 的产品从 `dev` 发布测试版，将验收通过的候选晋升到 `main` 后发布正式版。[项目版本与发行约定](https://github.com/chrono-harness/chrono-harness-main/blob/dev/docs/contributing.md#开发与发行分支)

## 宿主如何选择

`.chrono-harness/rules.json` 缺省时采用默认规则。若只屏蔽本文，使用 `{"mode":"all","exclude":["collaboration.github-contribution"]}`。若只选本文，使用 `{"mode":"only","include":["collaboration.github-contribution"]}`。身份事件有独立的规则 ID，贡献约定和身份协议可分别选择。设置 `{"mode":"off"}` 关闭继承，宿主自己的约定仍可写在根指南的生成区块之外。[规则选择与同步](../README.zh-CN.md)
