# Develop chrono-harness-instructions

[简体中文](USAGE.zh-CN.md) · [Host guide](../CLAUDE.md) · [Product manual](../README.md) · [Project and examples](https://github.com/chrono-harness/chrono-harness-main)

This repository owns default agent instructions, the rule selection protocol and the `chrono-instructions` generator. Target `dev` for daily work and PRs. The project reserves `main` for stable releases. See the [release procedure](../README.md#release-the-binary) for this product's preview promotion workflow.

## Set up a checkout

From the root, review the [pinned recipe](../.config/mise/conf.d/chrono-harness.toml) and run the following commands.

```sh
mise trust
mise run harness-setup
```

Setup installs tools and refreshes the root guide. The default policy is `pinned`. In [template answers](template-answers.yml), `tool_versions` selects stable, preview or an exact tag per tool. To try each selected organization tool's latest preview, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Use `stable` or an exact `v` tag instead when needed. Run normal setup again to restore the repository selection. CI installs registered tools through `.chrono-harness/ci/install.sh`. The same rules apply on branches, tags and detached HEAD.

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
