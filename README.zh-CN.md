# chrono-harness-instructions

[English](README.md) · [开发入口](.chrono-harness/USAGE.zh-CN.md) · [贡献约定](docs/contributing.zh-CN.md) · [中文规范](spec/catalog.zh-CN.json)

按宿主规则生成项目指南。按 ID 跟随上游时选择[订阅](#继承上游规则)。自行维护源文、布局、Markdown 和技能时选择本地清单。同一宿主的受管块只选一种管理方式。

## 在新目录试用

先按下方发行说明安装二进制。进入尚无 `guide-demo` 目录的 Unix 工作区。

```sh
mkdir guide-demo
chrono-instructions init --host-root guide-demo --locale zh-CN
chrono-instructions generate --host-root guide-demo
```

打开 `guide-demo/CLAUDE.md`。相对链接 `AGENTS.md` 指向同一指南。第二次生成应报告零个文件改变。文件数只说明写入结果，生成不运行判官。

## 安装与维护本地目录

编辑 `.chrono-harness/instructions/catalog.json` 和 `.chrono-harness/instructions/manifest.json` 来选择引用、路径、语言和布局。新根指南默认使用简体中文。`--methodology FILE` 将文件原样保存为单个内容节点，未指定语言时为 `und`。`--host-context FILE` 提供宿主文字。两者都要求可读的 UTF-8 普通文件。已登记时省略选项会保留已有输入，显式冲突会在写入前报错。

使用 `cargo build --locked --manifest-path crates/instructions/Cargo.toml` 构建。运行 `mise run harness-setup` 为所选 Chrono 工具安装最新正式版并刷新指南。提交本次改动后，运行 `mise exec -- ./check.sh` 检查格式、构建、测试和证明。本地检查使用本次选中的[登记命令](.chrono-harness/ci/component.json)，读取 Verus 返回的编译依赖，将生产判法和独立预期的完整字节逐项与本次输入核对。

`init --host-root DIR` 在宿主内登记输入并创建指南；`generate --host-root DIR` 根据已登记的输入更新指南。运行期间独占该宿主，失败时仅回滚仍与本次发布匹配的对象。成功或完整回滚后自动删除临时目录。回滚遇到独立改动时，错误中给出精确路径和仍保存原件的工作树临时目录。中断后从 Git 核对工作树并重新执行。长期保留的源文件和生成指南归宿主 Git 管理。

如需文件日志，安装 `chrono-diagnostics` 并在宿主的 `.chrono-harness/logging.json` 选择目录、大小、份数和可选保留时间。指令工具通过已发布的 `cli-events-v1` 协议交给该工具写入。查看所选目录下的 `runtime.jsonl`，按 `producer=chrono-instructions` 选取记录。旧版写在该目录的 `chrono-instructions/` 子目录，升级前仍需留存的日志可转入宿主的持久存储。未配置文件日志的安装可以单独运行。

从[本工具的发行页](https://github.com/chrono-harness/chrono-harness-instructions/releases)选定标签，下载对应平台的二进制、`methodology-attribution.md`、`trureturing-Apache-2.0.txt` 和 `SHA256SUMS`，验算 SHA-256 后安装为工作树外的 `chrono-instructions`。升级和回退按所需标签独立替换该二进制。

Issue 分类、分支命名、PR 的关联与关闭及宿主选择方式见[贡献约定](docs/contributing.zh-CN.md)。

本仓贡献者可用 [chrono-pr](https://github.com/chrono-harness/chrono-harness-pr) 创建或核对指定 PR，按需处理操作结果附带的提醒。[查询指定候选](.chrono-harness/USAGE.zh-CN.md)

## 本仓检查

从本仓根目录运行 `mise exec -- ./check.sh`。它安装本仓固定的发行工具，按 Git 基线和候选的 FILEMAP 选择操作。事务修复的变更同时运行产品证明、独立测试证明及原生回滚用例。GitHub 的 `Instructions / recovery` 单元上传真实报告和编译回执，`check` 汇总作业使用 `chrono-harness check --collect` 读回这些原件。CLI 会报告原操作失败原因。

## 继承上游规则

模板可以在 mise 的 `[env]` 中设置 `CHRONO_INSTRUCTIONS_LOCALE = "en"` 或 `"zh-CN"`，供 `rules` 和 `sync-rules` 读取对应语言的公开规则。未设置时沿用中文。`publish-rules --locale en` 从同一 catalog 导出英文快照。

在仓库根目录运行 `chrono-instructions rules --host-root .`。命令每次读取上游最近一次通过检查后发布的数据，将本仓接纳的规则和 ID 写到标准输出。运行 `chrono-instructions sync-rules --host-root .` 会把相同的选择写入根 `CLAUDE.md` 的生成块，并将 `AGENTS.md` 链接到它。本仓追加说明保存在块外。克隆仓库后可以直接阅读已提交的全部规则。重复同步相同规则时文件保持原样，获取失败时保留已有规则。读取规则需要 HTTPS 和 curl。上游暂不可用时命令返回错误；本地说明仍在仓库内。

使用 `chrono-instructions rules --host-root . --trace` 只读核对继承规则。JSON 中的 `selection` 给出宿主策略和输入摘要，`source` 指向此次读取的语言、URL 和原始发布数据的 SHA-256。每项 `rules` 保留 ID、正文 SHA-256 和是否选中。关闭或空白名单时不联网，来源为空。固定宿主提交和这些摘要后再比较两次读取。

固定程序版本后，跨仓查询用 `chrono-instructions rules --host-root . --trace --embedded` 离线核对相同宿主。此时 `source.url` 为 `embedded:rules.json` 或 `embedded:rules.en.json`，摘要取自同一程序按该语言执行 `publish-rules` 的输出。按目录摘要、语言、ID 和正文摘要区分规则。只有选中且受管块为 `current` 的规则才计入当前指南，别名不重复计数。此结果只针对本次内置目录，线上发布可能已前移。

`guide` 单列 CLAUDE.md 的摘要、AGENTS.md 是否为正式别名以及宿主自有段落的字节区间 `[start,end)`。受管块与本次选择逐字相同为 `current`，不同为 `stale`，缺少文件或受管块为 `missing`。查询成功退出 0，读取或校验失败退出 1。实际采用 `use` 保持 `unknown`，由执行者用读取的指南摘要、规则 ID 和具体行动补证。单独引用、生成或选择一条规则都无法证明执行者用过它。

缺省时接纳全部上游基础规则，包括今后新增的 ID。需要定制时，在本仓 `.chrono-harness/rules.json` 选择一种写法。

| 选择 | 文件内容 |
| --- | --- |
| 接纳全部 | `{"mode":"all"}` |
| 接纳全部，屏蔽指定规则 | `{"mode":"all","exclude":["job.wait"]}` |
| 只接纳指定规则 | `{"mode":"only","include":["job.wait","artifact.cleanup"]}` |
| 关闭上游规则 | `{"mode":"off"}` |

选择按完整 ID 匹配。上游修改同一 ID 的文字会随下次读取生效。已移除的 ID 自动失效。关闭和空白名单均可离线使用。可在[公共规则数据](https://raw.githubusercontent.com/chrono-harness/chrono-harness-instructions/published-rules/rules.json)查看当前可选 ID。

默认规则 `communication.plain-language` 用一条可核实的测试结果说明怎样写给新读者。`recovery.bounded` 说明读写超时、编译失败、断言失败、磁盘不足和进程被终止时怎样查原错，何时可以重试。两条可以分别开关。外部写入超时的例子给出安全重放的条件和盲目重发的反例。[异常处置模型和运行方法](docs/recovery-model.zh-CN.md)

上游维护者修改产品的 catalog 或默认 manifest 后，dev 的检查通过即自动发布规则。下游无需更新二进制、模板或提交。维护自己完整登记的项目也可继续使用 init 和 generate。

整份 catalog 校验以及每个输出的依赖遍历使用同一 Verus 实现。遍历保留根和引用的声明顺序，返回恰好所需的原节点，且依赖先于引用者。布局按节依次取得对应 ID 的原正文。指南渲染与 feed 序列化使用这份正文列表，零字节正文不进入列表。仅含空白的正文可以参加指南渲染，发布 feed 时须遵循下游的非空白规则。标准库树集合按完整字符串比较和查找，Serde 解码并编码数据，Unicode 去首尾空白由 Rust 提供。文件读取、渲染标记、网络和事务由各自入口处理。

事务生成的正式检查同时收取产品和专属测试的 Verus 原件，并执行中途发布失败的回滚用例。该用例通过独立测试构建观察当前线程实际进入 `publication_decision::repair`，同时验证宿主文件恢复。移除这次生产调用会让用例报告 `E_VERUS_COVERAGE`。本项覆盖被执行的回滚场景。优化后的发行二进制及其他函数的实际调用覆盖仍须分别验收。


## 命令失败时如何排查

用 `mise exec -- env CHRONO_INSTRUCTIONS_LOCALE=zh-CN chrono-instructions --help` 查看中文提示。未指定语言时提示使用英文，订阅规则沿用中文。保留原始诊断。用法或日志配置、传输错误退出 2，命令或输出失败退出 1。

| 代码 | 核对内容 |
| --- | --- |
| `E_USAGE` | 查阅 `--help`，检查参数顺序、缺值、重复和必填路径。 |
| `E_GENERATION` | 检查登记、源文件、UTF-8、链接、标记和独立修改。先保全回滚原件。 |
| `E_RULES` | 检查选择 JSON、语言、网络和上游格式。有本地清单时使用 `generate`。 |
| `E_GITHUB_EVENT` | 核对原始输入、事件结构、机器别名和信任绑定。无法验证时身份保持未知。 |
| `E_LOG_CONFIG`、`E_LOG_WRITE` | 检查日志配置、存储和实际操作状态，再决定能否重试写入。 |

## GitHub 工作事件

### 验证受保护的 agent

接收方给需要识别的 agent 登记稳定的 `principal`。每个 `(principal, machine)` 对应一把独立的 OpenSSH Ed25519 公钥。换账号或 bot 时沿用该绑定，换机器时登记新绑定。同一机器可以运行多个会话。已验证会话用 `(principal, machine, session)` 区分，跨会话工作用 `task` 关联。签名者报告运行时路径、模型、父会话和执行结果。需要授权委派时，另核对父方签发的记录。

**登记公钥。** 发布方用专用的 OpenSSH Ed25519 私钥签发事件。当前工具读取本地无口令的 OpenSSH 密钥文件，私钥只对负责该身份的运行账号可读。在接收方独立控制的配置中登记公钥，例如用下面的命令生成一行绑定。通过已有可信渠道核对公钥指纹。验证服务从受控配置读取这份文件，候选 PR、评论和正文提供的密钥没有登记效力。

```sh
jq -n --rawfile pub signer.pub '[{principal:"release",machine:"builder-a",public_key:($pub|rtrimstr("\n"))}]' > bindings.json
```

轮换时以新公钥替换对应行，撤销时移除该行。读取器按当前配置验证，重复名称绑定或复用公钥会使验证失败。机器名标识被授予密钥的运行环境。能够读取同一私钥的进程都能以该身份签发，包括密钥被复制后的持有者。

**签发和读取。** 先创建可编辑的 GitHub 对象，以取得它的永久节点 ID。对象分配完成前，受保护身份为未知。以下示例使用已创建的 Issue 评论。Issue、PR、评论和评审使用各自 REST API 的原对象。签名者把 `signed.md` 写回同一对象的 body。接收方从独立选定的 GitHub API 地址读取当前完整对象。

```sh
gh api "repos/$OWNER/$REPO/issues/comments/$COMMENT_ID" > object.json
# event.json 只含 agent、session、model、parent、task、event、action、state、target。message.md 是准备发布的正文。
jq -n --slurpfile e event.json --rawfile b message.md \
  '{event:$e[0],body:$b,principal:"release",machine:"builder-a"}' > request.json
chrono-instructions event-format --sign-key signer --source object.json < request.json > signed.md
jq -n --rawfile body signed.md '{body:$body}' | gh api --method PATCH \
  "repos/$OWNER/$REPO/issues/comments/$COMMENT_ID" --input - > /dev/null
gh api "repos/$OWNER/$REPO/issues/comments/$COMMENT_ID" | chrono-instructions event-read --trust bindings.json
```

成功退出 0，输出 `authentication=verified`、`principal`、`machine`、九字段 `event` 和来自 API 的 `github` 对象。两个账号即使分别显示 MEMBER 和 NONE，也可以代表同一签名身份。`github.author_id` 和 `author_association` 描述原对象作者。评论可能经第三方编辑。敏感动作须从受信任的 GitHub 事件或凭据取得实际操作者，另查其在目标仓的有效权限及宿主规则。缺失的关系为 null。调用者必须确认期望的 principal，再按其权限消费事件。未知密钥、来源不符、旧记录或签名失败均退出非零。保留未知，禁止降级到正文自报后执行受保护动作。

**互操作。** 签名事件使用三行结构。首尾版本写 v5，摘要尾部追加 `` · **principal** `NAME` · **machine** `NAME` ``，两个名称均匹配 `[a-z0-9][a-z0-9._-]{0,99}`。结尾为 `<!-- /chrono-agent:v5 event=UUID sig=BASE64 -->`。签名消息为 UTF-8 编码的 `node_id + LF + html_url + LF + 十进制 user.id + LF + 正文`。最后一项包含从正文首字节到末行 event UUID 最后一个字节的完整内容。CRLF 归一为 LF，允许签名框后一个终止换行。签名采用 OpenSSH SSHSIG v1、命名空间 `chrono-agent-v5`、Ed25519、SHA-512 和空 reserved 字段。BASE64 是带标准填充的 SSHSIG 二进制编码。

输出的 `message_sha256` 是上述签名消息的 SHA-256 小写十六进制摘要。同一已签原件再次送达时，以 `(principal, event.event)` 去重。触发有副作用的动作前，消费方应把接收记录和执行去重放在同一持久事务或使用相同幂等键。同一键收到不同签名消息时保留冲突。读取器逐件验证，无法判断另一进程是否已经处理。签名认证消息来源，检查是否通过仍须读取原始运行结果。

### 查看普通事件的发起机器

新会话开始时，在发起机用 `command -v chrono-instructions` 查看命令路径。可信的独立安装可直接运行 `chrono-instructions machine`。若命中 mise 的命令代理（shim），项目的信任检查可能在程序启动前阻断调用。此时离线定位已安装的程序，直接用绝对路径调用。

```sh
dir=$(MISE_OFFLINE=1 mise --no-config where http:chrono-instructions) &&
  "$dir/chrono-instructions" machine
```

首次回复显示一次公开名称。定位或执行失败时说明错误，机器名保留未知。禁止为此授信、安装工具或猜测名称。

发布本机普通事件时，给 `event-format` 的 JSON 省略 `machine`。两个命令共用同一个 Rust 解析器。预览成功只输出名称和一个换行，GitHub 摘要和 `event-read` 的 JSON 显示相同名称。

要自定义，在用户主目录创建 `~/.chrono-harness/machine`，写一行公开别名，例如 `build-a`。可带一个 LF 或 CRLF。文件存在时优先使用，读取失败、内容无效或形似 IP 地址时退出 1，不回显原值。请勿写入真实主机名、域名或敏感数据。此值会公开，多个账户需要同名时使用相同配置。

只有文件缺失时才调用系统 `gethostname`。去掉末尾的一个点，把 ASCII 大写字母转成小写。计算 SHA-256，输入依次是 ASCII 的 `chrono-instructions/github-event/hostname/v1`、一个零字节和处理后的主机名字节。按高位优先顺序将前 36 位分为四个 9 位索引，从[固定词表](crates/instructions/src/github_event.rs)按下标 0 到 511 取词，用 `-` 连接。例如 `studio-a` 得到 `cozy-wood-barn-raven`。不查询网络，不输出原主机名、IP 或系统标识。读取失败或主机名为空时设置别名。

相同主机名得到相同结果，重命名可能改变结果。设备同名或需要跨改名保持稳定时，为各设备设置固定别名。不同输入的摘要若独立均匀，空间 M = 512⁴ = 68,719,476,736，n 台至少一对重名的概率为 1 − ∏(1 − i/M)，i 从 0 到 n−1。1,000 台约 0.00073%，10,000 台约 0.073%。知道候选主机名的人可复算，普通事件仅供关联，受保护操作仍需 v5 验签。

代发或重送保留原事件的 `machine`。另一台机器发起的新事件由当地工具取名。
session 使用运行时的原生会话 ID（Codex 使用 CODEX_THREAD_ID），完整保留，供恢复会话。只有缺失时才生成一次 UUIDv4。parent 使用直接父会话 ID，根写 -。会话 ID 匹配 `[A-Za-z0-9_][A-Za-z0-9_./:+-]*`。task 和 event 各自使用独立的 UUIDv4。同一 task 可包含多个会话和模型，同一会话可以在事件之间切换模型。每个新动作或状态变化使用新的 event。用 GitHub API 读取原始 body。下列命令输出转换失败时退出 1，成功时退出 0。

~~~sh
chrono-instructions event-format < event.json
gh api repos/OWNER/REPO/issues/NUMBER | jq -j .body | chrono-instructions event-read
chrono-instructions event-regex
~~~

普通事件 v6 使用 agent、session、model、parent、task、event、action、state、target、machine 十个字符串。machine 匹配 `[a-z0-9][a-z0-9._-]{0,99}`。model 写运行时提供的当前模型 ID 或别名，符合 `[A-Za-z0-9][A-Za-z0-9._/@:+-]*`，如 `gpt-5.4` 或 `claude-opus-4-6`。运行时未提供型号时写 `unknown`。省略 model 也生成 `unknown`。它生成以下三行，页面会显示中间的摘要。用户可以先写任意说明，空一行后附上完整记录。首尾 event 相同，session 与 task 可跨事件关联。

~~~markdown
<!-- chrono-agent:v6 event=e1000000-0000-4000-b000-000000000000 parent=- task=a1000000-0000-4000-8000-000000000000 -->
**Agent** `codex/root` · **session** `058ca5a5-1923-4ec4-8cf6-74a1694a510d` · **model** `unknown` · **action** `review` · **state** `succeeded` · **target** `org/repo#12` · **machine** `build-a`
<!-- /chrono-agent:v6 event=e1000000-0000-4000-b000-000000000000 -->
~~~

用 `event-read` 读取 GitHub API 的原始 body，正文可用 LF 或 CRLF，末尾可有一个换行。读取器识别 Markdown 顶层结构，核对记录唯一、完整、位于文末且各 ID 独立。引述、围栏和嵌套 HTML 示例中的内容按正文处理。保存事件时连同 GitHub 作者、原始对象 URL 和创建时间一起保存。

`event-regex` 提供 Python、PCRE2 和 JavaScript 均可使用的跨行表达式，匹配完整的三行内容，捕获组 1 到 10 依次为 event、parent、task、agent、session、model、action、state、target、machine。`\1` 要求末行 UUID 与首行逐字一致。各环境关闭多行、忽略大小写和 dotall 模式。比如在 Python 中可使用 `re.fullmatch(pattern.rstrip("\n"), frame, flags=re.ASCII).groups()`。应从 Markdown 中识别出顶层候选后再匹配。正文原样复制仍能通过语法校验。[可复制正则](assets/instructions/github-event-v6.regex) · [完整规则](assets/instructions/catalog.json)

工作事件读写复用两份登记的 Verus 根。实际 CLI 根据 pulldown-cmark 的块类型、原始字节范围和嵌套顺序识别顶层标记，并检查标记唯一性及最后可见段落的位置。读取器根据版本选择对应正则，Serde 负责 JSON 编解码。Verus 判法根据捕获结果报告对应版本的畸形错误，先比较首尾 event，再核对四个 ID 各自独立。读取器最后检查正文分隔。格式化通过同一读取器核对九个共用字段和机器名。登记检查同时收取生产根、独立预期根和实际读取器的原生测试。

上游规则的选择由正式检查收取生产及独立预期证明。规则 ID 和上游重复行按完整字节比较，选中条目保持上游顺序。关闭或空单选可离线使用。同步前检查输出是否包含受宿主管理的界标，失败时保留原指南。JSON 解码、Unicode 去首尾空白、树集合按键查询、网络和文件事务按各自边界工作。

## 发布本仓二进制

dev 的来源检查通过后，Release 工作流在 Linux x86_64 和 macOS arm64 构建并发布预览。维护者选择本仓已公开的预览标签，运行 `gh workflow run release.yml --ref dev -f preview="$PREVIEW_TAG"`。发行器核对该标签、固定源码、本仓 CI 和公开资产摘要，使用已验收的预览资产发布正式版。采用方自行选择安装版本和验证方式。

如需从已有正式版恢复本仓安装 Action，运行 `gh workflow run replay-install-action.yml --ref dev -f tag="$STABLE_TAG"`。

## 本地检查产物

原生编译在 `target/native-checks/` 下按次分配目录。正常完成会立即回收。强制中断后，已配置的同一小时维护任务负责清理超过 24 小时且没有进程持锁的目录。失败原件需要长期保留时，请在窗口内转存。

本仓的单元和汇总检查在各自的业务目录发布原件。判官读回本次 Verus 编译库及依赖文件后，成功的操作会释放这两份文件。检查报告的保留窗口为 24 小时，需要长期保存的报告及其引用原件须在窗口内按相对路径转存，并在检出外读回。

运行 `mise run harness-maintain-checks` 可执行一轮本仓的检查产物维护。已到期的成功报告在读取和交付义务结束后释放，后续维护轮次回收失去引用的原件。没有业务事件或显式维护时，到期的文件会继续占用磁盘。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list instructions` 浏览本仓条款。[本产品规范](spec/catalog.zh-CN.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)
