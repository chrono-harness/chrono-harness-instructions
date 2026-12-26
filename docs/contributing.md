<a id="github-贡献约定"></a>
# Contribute on GitHub

[简体中文](contributing.zh-CN.md) · [GitHub work events](../README.md#github-work-events)

Read the target repository's `AGENTS.md` for its entry point, checks and target branch. Hosts selecting `collaboration.github-contribution` adopt the conventions here. Each host records its actual branches, enabled labels, required checks, merge method, release process and cross-repository coordination entry point.

Describe an issue through the problem or desired result. Explain the effect of a PR. Keep activity logs, code dumps, lengthy logs and bulk data out of both descriptions. Link to files, diffs, checks or attachments for evidence.

## Issue

State one observable outcome, such as “Return immediately when a PR conflicts.” Search open and closed issues in that repository first. Open an issue when the work needs multiple PRs or follow-up. Adopters can track version upgrades in their own repositories. Small changes verifiable in a single PR can go directly to review.

When splitting work, describe what each contributor can verify and ship independently. If two changes must travel together, say which result cannot be verified separately. Leave the [branch choice](#work-branches) to each delivery, even when several PRs address the same issue.

When taking an issue, each agent immediately comments in one or two sentences about its own part. For example, “I’ll verify installation on Linux ARM64 and post the results here.” Hosts using work events append a `task` / `started` event to that comment.

Choose one primary label for an ordinary issue. Use the host's web form, `gh issue create --label <primary-label>` or the API's `labels`. When reclassifying, replace only the primary label and keep other valid labels.

| Label | Purpose | Include |
| --- | --- | --- |
| `bug` | Existing behavior deviates from expectations | Version or SHA, reproduction, expected and observed results, original failure link |
| `enhancement` | Feature, improvement, engineering task or cross-repository roadmap | Consumers, deliverables, dependencies and acceptance conditions |
| `documentation` | Guide, example or reference | Reader, point of difficulty and task they should be able to finish |
| `question` | Usage or behavior needs explanation | Goal, version, attempts and precise question |

Features, roadmaps, engineering tasks and bug fixes require an acceptance checklist in the issue body on every interface. Start with at least one unchecked GitHub task. Put each observable result on its own line. Maintainers mark each verified item `- [x]` in the original body. A roadmap can link evidence from the responsible repository in each item.

```markdown
- [ ] A contributor can enter separate acceptance conditions in the feature issue form of a new template host.
- [ ] After submission, the maintainer can check one verified outcome while leaving the others open.
```

Optional labels include `accessibility` for accessibility impact, `help wanted` for available work and `good first issue` for a bounded task with onboarding guidance. Link the original for `duplicate`. Explain `invalid` or `wontfix`. Use GitHub state and closure reasons for lifecycle and milestones for scheduling. Name blocking issues in the body when order matters. Follow the publisher's convention for automated failure reports.

<a id="在下游发现上游问题"></a>
### Investigate an upstream problem from downstream

Default to fixing proven defects. Before changing an upstream template, tool or library, identify the affected version, existing contract and expected and actual results. Show the upstream cause with an original failure or minimal counterexample. With insufficient evidence, keep the cause unknown and leave upstream unchanged.

A tool rejecting a valid field it promises to accept qualifies for repair. Supporting a new field the tool correctly rejects is a feature. Even with write permission or a hotfix label, adding an upstream feature requires explicit user authorization for that feature. Stay within scope. Keep downstream concepts, configuration and business rules downstream.

Give upstream maintainers a case they can reproduce without the consumer’s repository. For example, suppose version 2 accepts a nonnegative count but rejects zero. In the issue or PR, cite the contract, show the input `{"count":0}` and give the expected success and actual error. Keep the original project paths, configuration, logs and business mapping downstream. Renaming the consumer must leave upstream code, documentation and tests unchanged.

When permitted, make the smallest repair that restores the contract. Verify the standalone case and open a PR under the upstream contribution process. A fork PR is also an option. Repeat the original operation downstream with the fixed version.

Without repair permission, open or reuse an upstream issue for the same problem. Include the version and reproduction. Link it from a tracking issue in the affected repository. State the affected operation and recovery check. For example, after an installer fix, repeat the original failing installation with the fixed version and record results locally.

### Issue ASCII diagrams

Engineering issues default to a detailed ASCII diagram. Start with the question a new contributor must answer. Choose participants, data and decisions that explain it. Roadmaps can label deliveries and dependencies with child issue numbers. Use prose alone only for a one-sentence issue with no relationship to explain.

Why does this PR accept a newly generated cost report but reject the previous PR's report?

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

Follow the old report through the diagram. `cost` produces it. `mixed` obtains the expected commits from the current PR and compares the reported candidate. The previous candidate follows the stale path. Submit the old report to the same entry point to observe rejection. [Example PR #41](https://github.com/chrono-harness/chrono-harness-example/pull/41) also shows acceptance with full changed-path coverage and rejection for a missing path.

<a id="工作分支"></a>
## Work branches

Before creating a worktree, identify the result this PR will deliver. Assess each contribution to a cross-repository roadmap separately. A parent issue's branch does not determine the choice. Start a short-lived branch from the host's latest registered development branch and run all mandatory checks on either branch.

- Use a fresh `integration/` branch for changes to stability, rules or gates, or work requiring joint verification. Name the constraint or decision that changes, or explain what would fail if the parts shipped separately.
- Otherwise, default to `feature/` for an independently verifiable and deliverable feature, fix or documentation change. A checker can fix a message without changing its verdict. Running the usual tests or proofs does not by itself require integration.

Reassess when the scope changes. If a message fix grows to change a rejection condition, move the affected work to a fresh `integration/` branch. Conversely, if a gate rollout uncovers an independent fix to how a test collects output, keep the original candidate and failure evidence. With the same assertions, checks and verdicts, deliver that fix on its own `feature/` branch. Verify the actual changes against the intended result before opening the PR.

Use lowercase English words separated by single hyphens. Words may contain digits. Prefix the phrase with the positive local issue number when available. Give concurrent branches for one issue distinct deliverables.

| Example | Branch |
| --- | --- |
| Fix conflict reporting for local issue #42 | `feature/42-report-pr-conflicts` |
| Verify the merge flow for that issue | `integration/42-check-merge-flow` |
| Independent documentation update | `feature/document-release-tags` |

Ordinary work branches match this whole expression. Put cross-repository issue numbers in the PR body with the full repository name. Follow owner configuration for long-lived, release and other dedicated branches.

```regex
^(feature|integration)/([1-9][0-9]*-)?[a-z][a-z0-9]*(-[a-z0-9]+)*$
```

<a id="pr-和交付"></a>
## PRs and delivery

1. **Titles.** Use `type(scope): outcome` for human-authored commits and PRs. Scope is optional. Identify the affected component when several exist. Choose `feat`, `fix`, `docs`, `refactor`, `perf`, `test`, `build`, `ci`, `chore` or `revert`. Describe each commit's own change and the whole result in the PR. Use the PR title for a squash merge. See [Conventional Commits 1.0.0](https://www.conventionalcommits.org/en/v1.0.0/).
2. **Body.** Summarize consumer impact. Link issues and checks and explain pending acceptance. Hosts selecting `collaboration.github-agent-identity` append the actual [work event](../README.md#github-work-events). Use the [English template](../.github/PULL_REQUEST_TEMPLATE.md) or select `?template=PULL_REQUEST_TEMPLATE.zh-CN.md` on the comparison URL for the [Chinese template](../.github/PULL_REQUEST_TEMPLATE/PULL_REQUEST_TEMPLATE.zh-CN.md).
3. **Linking.** Use `Refs #42` or `Refs owner/repo#42` for progress. Use `Closes #42` or `Closes owner/repo#42` only when merging into the default branch satisfies all acceptance. Use `Refs` for intermediate integration PRs or pending release or landing CI. State the remaining work in the issue.
4. **Merge.** Follow the owner's registered target and checks. For staged integration, merge into the integration branch first. After acceptance, propose that branch to development. Verify independent PRs in parallel. Recheck the new SHA after a head update. Resolve conflicts and verify affected behavior.
5. **Delivery.** Record the merge SHA, actual landing checks and public release evidence. Adopters choose versions, schedule upgrades and verify installed results. Use completion events for PRs, pushes and CI, then inspect original runs. After verification, clean up delivered branches and worktrees under host lifecycle rules.

Before reporting completion, verify each related issue against its own criteria, including children and the roadmap. As the last item passes, check the verified items in the original body, add evidence and inspect GitHub state. Close any still `OPEN` issue as completed and confirm `CLOSED`. A child requiring only a merged fix can close while a parent awaiting a stable release records the pending version and next step.

For issue #42, create `feature/42-report-pr-conflicts`. Commit `fix(pr): return immediately on conflict`, then `test(pr): cover conflict exit status`. Open the development PR with the fix outcome as title. Include `Refs #42` and the observed exit status.

Mark breaking public interface changes with `!` before the colon for any type or a `BREAKING CHANGE: impact and migration` footer. For example, `feat(cli)!: remove --json` needs a replacement flag in the body. Choose the version from the entire candidate's impact on published interfaces. Chrono Harness products publish previews from `dev` and promote accepted candidates to `main` for stable releases. See [project version and release conventions](https://github.com/chrono-harness/chrono-harness-main/blob/dev/docs/contributing.md#开发与发行分支).

<a id="宿主如何选择"></a>
## Host selection

The default applies when `.chrono-harness/rules.json` is absent. To exclude this convention use `{"mode":"all","exclude":["collaboration.github-contribution"]}`. To select it alone use `{"mode":"only","include":["collaboration.github-contribution"]}`. Identity events have an independent rule ID. Set `{"mode":"off"}` to disable inheritance. Host-specific instructions can still live outside the generated block. See [selection and synchronization](../README.md#subscribe-to-rules).
