# How the author organized AI-assisted proof work

[Overview](README.md) · [Proof map](PROOF_MAP.md) · [Run the checks](QUICKSTART.md)

The author chose the research question, the protocol path and the claims to make. The author also set the rules for dividing work, reusing evidence and deciding when to request another review. AI coding agents helped design and implement that workflow. They analyzed the upstream code, proposed formal definitions, wrote and repaired Lean proofs, built the replay tools and drafted documentation. The author is responsible for the release and its claims.

## How work moved between sessions

The author separated planning from implementation. One session coordinated the work and assigned each worker a bounded proof or engineering task. A worker could use smaller agents for independent subtasks but remained responsible for one concrete result. The coordinator tracked dependencies, set resource budgets and reserved time for review and integration.

**Agentboard** was a local handoff system shared across sessions. Each task had one owner, a fixed starting revision, prerequisites, a time or resource budget, evidence links and a next action. An attempt log recorded what was tried, what failed or timed out and why the next attempt should differ. A new session could pick up an unfinished proof without reconstructing the entire conversation. The board stayed outside the release. A reader needs only the files in this package to check the proof.

| Problem | Design decision |
| --- | --- |
| Parallel work can leave reviewers idle until the end. | Workers handed off a fixed revision as soon as one claim was ready. Review could start while development continued. The coordinator checked for stalled handoffs and kept a list of independent tasks for blocked sessions. |
| Agents can rediscover earlier proofs or repeat expensive checks. | After an earlier progress argument was overlooked, the author requested an index of existing results. The index recorded which lemmas applied directly, which needed generalization and which assumptions still had to be proved. |
| A review can go stale when an imported proof changes. | Reuse depended on the claim, sources, tools, compiled objects and actual transitive imports matching the earlier evidence. Changed dependencies triggered checks of affected users. The [full release replay](QUICKSTART.md#verify-the-full-protocol-model) rebuilds every project dependency from source. |
| More sessions can overload the same machine or lose a long job’s result. | Agents shared a CPU queue for remote Lean jobs and reserved local disk space before building. Jobs had separate output directories. A job ID let the coordinator retrieve a result after a connection interruption without launching a duplicate build. |

## What counted as evidence

A worker handed over a precise claim, assumptions, revision, commands and results. A separate reviewer checked the statement and evidence, returning defects to the worker. An integrator checked affected proofs together on the integrated revision. The board tracked **delivered**, **reviewed** and **integrated** separately. Each check also distinguished failure, an unresolved result and a check that never ran.

One example shows why the proof index mattered. The author recalled an earlier proof that **from each reachable state there exists a way to finish**. A scheduler could still keep taking other steps forever. The new claim required showing that **the given execution finishes** under the stated service and polling conditions. Recording the quantifiers made it possible to reuse the earlier argument where it applied and identify the missing progress argument.

Three questions mattered even when Lean accepted the code.

- **Could the wrong output satisfy the statement?** The author challenged an example with a repeated expert ID. The [reader example](README.md#follow-one-token) now uses four distinct experts and explains the broader formal input domain. The [small proof](TwoRows.lean) shows that swapping two weights preserves the counts while breaking delivery.
- **Did we assume the goal?** Reviewers traced how progress and delivery follow on the [same execution](PROOF_MAP.md). A different schedule that can finish would be too weak. Assuming that the received messages already match would skip the [delivery question](HALO.md).
- **Can someone reproduce the result without our working context?** A fresh internal session received a fixed archive and execution constraints without the development conversation. It ran the example and full proof on Linux. The reviewers checked the actual loaded modules, project axiom inventory and exit records. This was an internal reproduction. External replication remains open.

Lean checks the formal statements under their assumptions. Review of the [TMA and hardware boundary](README.md#what-remains-open) remains necessary because a proof about the model cannot establish that every compiled kernel execution follows it.
