# Develop chrono-harness-instructions

[简体中文](USAGE.zh-CN.md) · [Host guide](../CLAUDE.md) · [Product manual](../README.md) · [Project and examples](https://github.com/chrono-harness/chrono-harness-main)

This repository owns default agent instructions, the rule selection protocol and the `chrono-instructions` generator. Target `dev` for daily work and PRs. The project reserves `main` for stable releases. See the [release procedure](../README.md#release-the-binary) for this product's preview promotion workflow.

## Set up a checkout

From the root, review the [base tool recipe](../.config/mise/conf.d/chrono-harness.toml) and run the following commands.

```sh
mise trust
mise run harness-setup
```

By default, setup resolves the latest public stable release of every requested Chrono command. The [template answers](template-answers.yml) set the default. Keep per-tool `tool_versions` choices (stable, preview or an exact tag) in sync with the [installation request](installer/request.json). The request also pins the Host Release resolver and its two platform checksums. The Rust and Verus pair stays fixed.

For a temporary selection, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Substitute `stable` or an exact `v` tag as needed. Normal setup restores the repository choices. These rules apply on branches, tags and detached HEAD.

Check selected versions and platform digests in `.chrono-harness/state/tool-selection/versions.toml`. Setup uses the selected Instructions binary to refresh the English guide from the published rules. [Compare the publication and embedded catalog](../README.md#check-which-rules-reached-a-host) and include the refreshed guide in the candidate before checking its snapshot.

The local checker uses the [component installer](ci/install.sh) to bind [registered commands](ci/component.json) from this checkout’s mise selection. GitHub Actions uses [fixed Action outputs](ci/fixed-components/action.yml) for the named bindings and the [base recipe](../.config/mise/conf.d/chrono-harness.toml) for the other tools. Dependency PRs update the Action pins separately.

<a id="本仓验证"></a>
## Verify a candidate

Edit the [product](../crates/instructions) or [rule sources](../assets/instructions). Run `mise exec -- ./check.sh` from the root. Follow the [contribution guide](../docs/contributing.md) for branches and checks. Query the exact PR head with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`. Act on relevant reminders returned with PR results or hand them off.

## Select a language

In a clean tree, choose English or Simplified Chinese with the pinned Copier version. Commit the answers and generated files together. Refresh the guide with normal setup and inspect `mise exec -- chrono-instructions rules --host-root . --trace` for the intended locale and a current block.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

For a single CLI invocation, set `CHRONO_INSTRUCTIONS_LOCALE=zh-CN` or `en`. A temporary override leaves the template answers alone.

## Scheduled maintenance

In the primary checkout, `mise run harness-setup` installs the [pinned worker](maintenance-worker.toml) for this clone. Every two hours it checks [registered outputs](cleanup.json) and linked worktrees. After six idle hours the worker checks for active users and preserves source changes before removal. Keep the maintenance receipt to [restore saved work](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理).

CI and linked checkouts skip installation. `CHRONO_WORKTREE_TIMER=off mise run harness-setup` skips installation once. To disable a previously installed worker, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` from the primary checkout.
