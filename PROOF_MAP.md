# A reading guide to the dispatch proof

[Overview](README.md) · [Assumptions](README.md#what-the-proof-assumes) · [Run the proof](QUICKSTART.md)

In the [worked example](README.md#follow-one-token), rank 10 sends one token to ranks 1 and 3. Suppose rank 1 gets a row with the correct expert IDs but the second and third weights swapped. The row count still looks right. **Which part of the proof detects the error?** Start with the specification, then follow a single run from scheduling to the reads of that row.

## Read the claim in five files

The [DeepEP](DeepEP/Correctness.lean) files are a short route into the proof. Start with the question you care about. For a first pass skip the internal imports.

| Question | File and declaration | What to look for |
| --- | --- | --- |
| What survives dispatch? | [Specification](DeepEP/Specification.lean) · `Delivered` | A permutation keeps positions and weight bits together. `delivery_iff` checks both directions against the six fields of the original record. |
| What does a run do? | [Protocol](DeepEP/Protocol.lean) · `transition`, `afterFinish` | Each step follows the protocol. At completion data and grant queues are empty and the state stays fixed. |
| Which runs qualify? | [Assumptions](DeepEP/Assumptions.lean) · `ValidInput`, `Conditions` | Separate ID validity from the polling graph, service, miss and scan requirements. |
| What exactly is proved? | [Correctness](DeepEP/Correctness.lean) · `Statement` | The full equivalence uses one trace and graph. Find the length bound, cold start and schedule above the equivalence. |
| How do I know this is the original claim? | [Audit](DeepEP/Audit.lean) · `checked`, `normalDispatch` | The original proof term must inhabit `Statement` directly. The shorter forward corollary keeps one set of witnesses per posting across every later cut. |

**Read the quantifiers.** You supply a run `v`, a graph `X` and a schedule. Under the conditions above, the proof supplies a first finish `m`. For **each** posting `q`, it supplies **one** set of witnesses that must work for **all** cuts `k ≥ m`. In `FinishesAndDelivers`, follow `referenceRows` to the observed rows. The proof cannot change the history to repair one bad weight at a later cut.

The first four files reuse existing definitions and supporting results. Only Audit imports the final root. The direct type check can catch drift in the statement, but a change inside a shared definition also requires reviewing that definition. The reader view focuses on the length-bounded, raw-scan variant. See the [variant table](README.md#inputs-and-bounds) for the other three tensor results. Run `python3 verify.py --reader` to check the core and this view together.

## Follow the original proof

| Open | Find | Question to ask |
| --- | --- | --- |
| [ODSpec.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODSpec.lean) | `Entry`, `encode`, `Delivery.tagged` | What must survive dispatch? |
| [ODJointRealize.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODJointRealize.lean) | `tensorAtLengthRawIff` | Under which conditions does dispatch finish and deliver the result? |
| [ODAtCall.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtCall.lean) | `AtResult` | Which outputs are guaranteed, and for how long? |

Each of the 1,829 full-proof modules is reachable by following imports from `ODJointRealize`. The diagram below follows the main implications in one theorem. You can skip most imports on a first read.

```text
Given a valid launch, enough room, a cold start and a matching schedule

RawInput v X dispatch
    │ rawSufficient
    ▼
FinishTest v X              first finish m, terminal check, polling record
    │ tensorAtLengthFinishTest  (use .mpr)
    ▼
batch identity, channel split, notification words, capacity witness fit
    │
    └── AtResult u fit v X  ── fixedPostingOfAt ──► FixedPosting u fit v X
            │
            └── issuedOfOutput ──► RawInput v X dispatch ∧ LowInput v X dispatch
```

Keep the trace `v`, polling graph `X` and schedule `dispatch` fixed. The proof cannot use one run to show termination and another to show delivery. In the Lean statement the **result is on the left** of `↔`. The short first branch recovers the conditions. To follow the argument from assumptions to output, start at `intro conditions` in the second branch.

## 1. Track the second selection

In [ODLayoutTensor.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODLayoutTensor.lean), `Arrays` holds 64-bit IDs and 32-bit weight patterns. For token ordinal `t`, `batch` reads its second selection at offset `4*t + 1`. The [domain check](README.md#what-the-proof-assumes) applies to live positions.

In [ODSpec.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODSpec.lean), compare `sent` with `Row.expand` and `received`. The former enumerates valid selections. The latter two expand receiver rows back into individual selections. For expert 6, `encode` changes the expert ID to local ID 2 on rank 1 and keeps the token, position and weight bits `b` together.

Read `Delivery.tagged` before `Delivery.length`. The tagged lists must be permutations of each other, so multiplicities matter even when row order changes. Swapping two **different** weight patterns breaks the match at position 1. The length field counts valid selections, so it too would miss the swap. Run `python3 example.py` to check both claims in [TwoRows.lean](TwoRows.lean).

## 2. Find the first finish

| Step | Where to look | What it contributes |
| --- | --- | --- |
| Match the schedule | [ODWorkerLoop.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODWorkerLoop.lean) · `Follows` | Each scheduled step selects the channel and operation recorded in the trace. Agreement alone permits idle steps. |
| State the four conditions | [ODJointSupply.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODJointSupply.lean) · `Supply` and [ODJointIssued.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODJointIssued.lean) · `RawInput` | The polling graph, service of persistent requests and quotas for recurring misses form `Supply`. The coordinator scan adds the [fourth condition](README.md#four-conditions-on-the-execution). |
| Derive progress | [ODChoiceFirst.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODChoiceFirst.lean) · `firstOfLiveness` and [ProgressResult.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/q1-progress-v1/ProgressResult.lean) · `actualFinish` | Service and settled samples yield fairness. Both channels finish, data and grant queues drain and the state stays fixed. The proof chooses the earliest finish. |
| Keep the evidence | [ODAtFinishTest.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtFinishTest.lean) · `finishTest_iff` | `FinishTest` packages that first finish with a terminal check and a polling record at the same cut. |

Look back at `rawSufficient` in [ODJointIssued.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODJointIssued.lean) to see how the conditions feed this argument. No finish time is supplied by the caller. The theorem gives no wall-clock bound.

## 3. Connect that finish to actual reads in the model

[ODAtTensor.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODAtTensor.lean) proves `tensorAtLength`. Each source token contributes at most one row per reader, even if several experts share a rank. This is why the bound on the two source lengths suffices for each reader. Follow `tensorAtLengthFinishTest` back to the root to see where the capacity witness `fit` enters the output statement.

The quantifier order in [`AtResult`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtCall.lean) matters. At finish `m`, take **any** posting `q` (which issues are sent and when). Choose a source map `H` and executions `Y, Z` **once for that posting**. Those choices must work at **every** later cut `k ≥ m`, including the finish itself.

- [ODObservedScan.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODObservedScan.lean) · `ObservedCut` connects the receiver observations at that cut to `Delivery` and the corresponding writers.
- [ODAtOutput.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtOutput.lean) · `ActualPairs` provides index and weight reads for every visit and position. `AtOutput` traces any qualifying pair at the same row and position to one visit, its two writers and the expected words. For our example, that is where local ID 2 and weight bits `b` are checked together.
- [ODFixedPosting.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODFixedPosting.lean) · `fixedPostingOfAt` keeps those witnesses for `OnPosting` on another polling graph if it passes both the whole-graph consistency and `AllSteps` tests on this trace.

## 4. Read the reverse implication

In [ODJointRealize.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODJointRealize.lean), `issuedOfOutput` takes `AtResult` back through `finishTestOfAt` and `issuedNecessary`. The established call and polling record supply evidence that a snapshot of two rows cannot provide. A successful device test alone therefore cannot establish the four execution conditions.

For the other three tensor theorems, change one choice at a time. **Low** changes [how a scan observes zero](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODIssuedRead.lean). **Peer** changes [how capacity is established](README.md#inputs-and-bounds). If you already have a generated layout, start at [`materialized`](README.md#starting-from-an-existing-layout).

The proof ends at modeled executions. For the remaining obligations about TMA completion, visibility, credit return and multi-node transport, see [the implementation boundary](README.md#what-remains-open).

## Try to break the claim

The [regression file](DeepEP/Counterexamples.lean) is checked by `python3 verify.py --reader`. The six release theorems do not import it.

| What changes? | What to inspect |
| --- | --- |
| Omit the clear, or start the next use without joining the previous one. | `missingClear` and `missingJoin` give consistent executions in a small counter model. A poll can still read 128 from the old publication. |
| Substitute a stale source domain at ticket 4. | `staleCursor` computes rows 192 and 193 for two consecutive tickets. The stale counter maps both to 192. It proves `check sixTickets` for a small frame. Only the prefix and row fields are exercised. The separate `reject` theorem rules out that substitution under the stated profile, shape and contracts. |
| Read from a previous generation or refund a slot too early. | `rejectPrior` and `rejectEarly` derive contradictions from the model contracts. These are conditional exclusions, not observations of a GPU. |

The cursor predicate `check` reads the first six source domains and the two destination rows at tickets 4 and 5. The small frame keeps those eight values. They match all eight original frames on this projection. It does not reproduce their full traces or establish an execution contract for the small frame.

Other checks stay in the main import tree. [ProgressNegative](verification/examples/deepep-dispatch-core/rdma-transport-v1/q1-progress-v1/ProgressNegative.lean) examines missing progress conditions, and [NWBrokenGraph](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-night-source-laws-v1/lean/model/NWBrokenGraph.lean) supplies the bad polling graph excluded by `badGraphExcluded`.

## Where the large examples went

[ParamLoop](verification/examples/deepep-dispatch-core/rdma-transport-v1/parametric-v1/ParamLoop.lean) and [DispatchAddress](verification/examples/deepep-dispatch-core/rdma-transport-v1/final-active-v1/DispatchAddress.lean) still use [DispatchGate](verification/examples/deepep-dispatch-core/rdma-transport-v1/final-active-v1/DispatchGate.lean). The instruction sites now import the protocol definitions and proofs they need without pulling in whole families of recorded traces. The five-file guide, the launch bounds and the six root theorems are unchanged.
