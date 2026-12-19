<a id="收据丢了能再做一次吗"></a>
# Can I retry after losing a receipt?

[简体中文](recovery-model.zh-CN.md) · [Rule selection](../README.md#subscribe-to-rules)

One machine asks another to write a record. The receiver writes it, but the reply disappears. The sender sees the same timeout it would see if the request had never arrived. Sending it again could produce two records. This applies to external writes, job submission and charges.

The [model](examples/recovery.smt2) tracks one operation with fixed identity and inputs. Each attempt consumes budget. The caller retains the first error's identity. The receiver counts the actual effects. The caller must establish whether a temporary failure has cleared, resources suffice and time remains. Route permanent errors to repair. For partial writes, running operations or unavailable results, keep the outcome unknown until the contract's evidence is available.

```text
Caller -> receiver -> receipt lost -> check the same operation
                                           |
                        effect confirmed --+--> finish without another write
      valid atomic key and input binding --+--> replay within budget
           finished with no effect proven -+--> retry after recovery
                                   unknown-+--> wait for evidence
```

Reuse the same key and input within the service's atomic deduplication guarantee. Without that guarantee, an authoritative read must prove the prior request ended without effect. An empty table can still mean a request is queued elsewhere. Match both receipts and authoritative confirmations to the same operation.

With Z3 installed, run the model from the repository root.

```sh
z3 docs/examples/recovery.smt2
```

| Query | Expected | Interpretation |
| --- | --- | --- |
| Counterexample at initialization | unsat | Full budget and zero effects |
| Legal step breaks an invariant | unsat | At most one effect, confirmed success implies one effect, attempts consume budget, first error retained |
| Finish after losing a reply | sat | Confirm the successful write and finish |
| Bypass the replay constraint | sat | The same non-idempotent operation writes twice |

The first two checks cover arbitrary nonnegative integer budgets. The last two exhibit reachable short paths. A budget bounds attempts. Recovery still depends on memory, connectivity and scheduling. A retry option in a transport library cannot establish operation identity, original errors, deduplication semantics or termination of an earlier request.

<a id="编译失败磁盘满断网各怎么办"></a>
## Handle compiler failures, full disks and network outages

A compiler needs seven units of memory. Five of ten are in use. Retrying immediately leaves it two units short. Wait for a job to finish and measure seven free units before trying again. For a killed process, inspect the exit record and memory history. A status alone cannot distinguish resource exhaustion from cancellation.

For an interrupted read of fixed bytes, back off and retry within the original time and attempt limits. For a full disk, reclaim expired unused outputs under host policy, verify free space and resume the original write. Repair repeatable assertion failures at the responsible input or program. When the cause is unknown, preserve the error and state for diagnosis. Only dependent work waits.

The [second model](examples/development-failures.smt2) enumerates failure causes, observed effects, resource recovery, remaining attempts, deadlines and cancellation. Its recommendation relies on observations from the actual task. Entering “no effect confirmed” for an unknown outcome can invalidate that advice.

```sh
z3 docs/examples/development-failures.smt2
```

Expect `unsat` for the unsafe action query, then three `sat` results. Witnesses cover safe retry, freeing resources first and repairing deterministic failures. Independent operations can wait and continue separately. Replacing the policy with “retry whenever budget remains” gives the ten-unit counterexample. Verify actual error retention, backoff and CPU scheduling from real runs.
