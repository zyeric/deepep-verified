# deepep-verified

**Delivery and progress in DeepEP V1 normal inter-node dispatch**

One token selects four different experts. Three live on one rank and the fourth lives on another. Dispatch should produce **two rows** and preserve **all four selections with their correct local IDs and weight bits**. Counting rows alone would miss a lost selection or a weight copied to the wrong position.

This project proves in Lean 4 that a modeled dispatch finishes and delivers those selections correctly on the **same run**. The result applies to a family of inputs and schedules under [explicit conditions](#what-the-proof-assumes). It covers a fixed protocol configuration. Whether every execution of the original CUDA kernel satisfies the model is [open](#what-remains-open).

[Example](#follow-one-token) · [Assumptions](#what-the-proof-assumes) · [Theorem](#what-the-lean-root-proves) · [Read the Lean](DeepEP/Correctness.lean) · [Proof map](PROOF_MAP.md) · [TMA and hardware limits](#what-remains-open) · [Replay](#quickstart) · [Related work](HALO.md) · [AI use](AI_USAGE.md)

![A token moves from rank 10 through one RDMA record and two NVLink queues to ranks 1 and 3. The proof links progress and delivery on this execution.](dispatch.svg)

**Try the example.** Run `python3 example.py` to check why reversing the rows is fine but swapping two weights fails. With Lean 4.35.0 installed, this takes seconds. The [full proof](#quickstart) checks both progress and delivery.

## Follow one token

Consider the normal, uncached inter-node path in DeepEP V1 at `9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee`. With multiple RDMA domains, [`Buffer.dispatch`](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/deep_ep/buffer.py#L355-L362) selects inter-node dispatch. The [C++ wrapper](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/deep_ep.cpp#L793-L891) checks notification counts, allocates outputs and launches the data kernel. The example below is a walk through the source. No device run is implied.

Take two nodes of eight ranks each (0–7 and 8–15) and 64 experts in contiguous blocks of four. A token at rank 10 selects experts `[5, 6, 7, 13]` with weights `[a, b, c, d]`. Rank 1 owns experts 5, 6 and 7. Rank 3 owns expert 13. Both ranks belong to domain 0, so [layout](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/layout.cu#L26-L94) counts four expert selections, two destination ranks and just one destination RDMA domain.

Expert 6 becomes local ID `6 − 4 = 2` at rank 1. It must still be in the second position with weight `b`. A row with that position accidentally cleared would still count as one row. The [delivery specification](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODSpec.lean) tracks each valid **occurrence** by source, token ordinal and position. A zero weight is valid data. The invalid ID `-1` excludes a position. The token ordinal comes from the model's record history. [`SourceMeta`](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L17-L36) carries only a source domain and destination bits.

### How the source routes the token

1. **Across nodes.** With low-latency mode off, [group setup](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/deep_ep/buffer.py#L117-L124) uses the [local index](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/deep_ep.cpp#L109-L111) to pick the root. Its [NVSHMEM rank](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/deep_ep.cpp#L215-L224) is the RDMA domain number. So [destination 0](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L73-L76) in rank 10’s group is global rank 2. The sender [packs the record](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L496-L590). Its coordinator issues a [chunk put and a tail increment](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L650-L687).
2. **On rank 2.** A [forwarder](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L743-L834) waits for local queue space and checks the RDMA tail. If the cached head is 0 and the observed tail is 1, it inspects slot 0. It reads `SourceMeta` **before** testing its destination bit. Even the forwarder for rank 0 must read that mask to skip the record. Selected copies advance local NVLink (NVL) queues. The NVL chunk limit can shorten the scan.
3. **At the receivers.** Each [receiver](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L873-L990) polls its NVL tail, takes a row, subtracts its expert base from owned IDs, writes `(-1, 0)` elsewhere and advances its NVL head. Separately, the [forwarder coordinator](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L832-L871) scans retirement flags and reported heads to return RDMA credit.

## What the proof assumes

The main tensor theorem takes a launch, a protocol trace, a worker schedule and a graph that records which writes the polling reads observed. It asks a conditional question about **that execution**. If the execution meets the conditions below, must both channels finish and must the output preserve every valid selection?

### Model and inputs

| Scope | What is fixed or required |
| --- | --- |
| Protocol | Normal uncached inter-node dispatch. One local peer index `g` gives two source ranks, `g` and `8+g`, and two destination domains of eight readers each. The example has `g = 2`. |
| Buffers | Two channels, four slots per RDMA and NVLink ring, NVLink chunk limit two. Choose the model’s NVLink lag from 0, 1 or 2 and supply padding. See the [Q1 launch](verification/examples/deepep-dispatch-core/rdma-transport-v1/q1-progress-v1/ProgressInput.lean). |
| Tensor | Per token, 1,536 hidden bytes, four signed 64-bit expert IDs and four 32-bit weight patterns. The [expert count](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODLayoutTensorCall.lean) is a multiple of 16 from 16 to 1,024. Each of the `E` experts belongs to one rank. Each ID is `-1` (unused) or in `[0, E)`. The proof preserves weight bits. It does not evaluate router scores. |
| Capacity | The simplest theorem bounds the two source lengths **together** by 44,739,242 tokens. The [peer variant](#inputs-and-bounds) uses supplied receive prefixes and bounds each destination’s row count instead. These are index arithmetic limits, not measured device capacities. |
| Execution | A [legal trace](verification/examples/deepep-dispatch-core/rdma-transport-v1/q1-progress-v1/ProgressChannels.lean) starts at the launch’s initial state and follows the model’s transition at every step. [`Follows`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODWorkerLoop.lean) requires the scheduled actor to select the channel and operation recorded by the trace, including idle steps. |

**Which IDs can a token select?** The [upstream test](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/tests/test_internode.py#L33-L45) takes top-k indices from one score per expert. Distinct experts can share a rank. The [API description](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/deep_ep/buffer.py#L332-L335) documents `-1` for unused positions. Lean’s [`Tensor.Domain`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODLayoutTensor.lean) checks each position independently, so its mathematical domain also includes repeated valid IDs. The proof makes no API guarantee for that extra case.

### Four conditions on the execution

A legal step sequence alone can stall. For example, an idle schedule can leave a worker waiting forever. The forward proof needs all four conditions below. They are properties of the supplied run, so checking the tensor shapes alone cannot establish them.

| Condition | What the run must provide | What this rules out |
| --- | --- | --- |
| Polling graph | [`Matches`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-night-source-laws-v1/lean/model/NWForcedCoherence.lean) ties each observed read to its source and value in the trace and fixes visible write order. [`LocalEdges`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-night-source-laws-v1/lean/model/NWNeighborIff.lean) constrains the causal edges between events. | Justifying a poll with an unrelated write, even if it stored the same number. |
| Worker service | [`PersistentAsk`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODHeadGrant.lean) requires a grant to the owner if the same watched request stays pending from some step onward. | Starving a continuously watched request. No round-robin policy is required. |
| Polling progress | [`RecurringQuota`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODMissRecurring.lean) requires a finite miss allowance for each noninitial write and lane when that lane keeps polling the word arbitrarily late while the value remains current. | Missing that publication forever under repeated polling. The allowance can depend on the write and lane. |
| Coordinator scan | [`Guarded`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODIssuedCover.lean) applies when an active scan reaches row 7. If any lane saw a zero retirement flag in the eight rows, both [designated lanes](verification/examples/deepep-dispatch-core/rdma-transport-v1/native-composition-v1/lean/parents/CoordinatorPass.lean) (0 and 1) must each have seen a zero somewhere in **that scan**. | A scan where one lane sees work remaining while a designated lane sees only retired rows. The zeroes may be on different rows. |

The [first three conditions](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODJointSupply.lean) are shared. [`RawInput` and `LowInput`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODJointIssued.lean) differ only in [how they test for zero](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODIssuedRead.lean) during the scan. Raw counts a zero if the pre-read flag was false or the lane offered a zero sample. Low uses the value in the polling graph. Either version suffices.

## What the Lean root proves

Start with [`Statement`](DeepEP/Correctness.lean) and [`normalDispatch`](DeepEP/Audit.lean). The first gives the full claim. The second extracts the first finish and the rows observed on that run. The [five-file reading guide](PROOF_MAP.md#read-the-claim-in-five-files) connects them to the [original theorem](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODJointRealize.lean), `Q1.OccurrenceDelivery.SourceCall.Choices.tensorAtLengthRawIff`. Fix the inputs, capacity, initial state and schedule agreement above. For that same trace and polling graph, the theorem proves both directions.

1. **Conditions → result.** The four execution conditions imply a first finish. Both channels complete, the modeled data and credit queues drain and the state stays fixed. At every later cut, the modeled receiver observations preserve the selections, their positions, local expert IDs and weight bits, up to permutation of the delivered list.
2. **Result → conditions.** The full formal result includes the finish and polling evidence. It implies the execution conditions. Seeing two correct output rows in a device test would give too little evidence to run this argument backwards.

Termination is derived in the forward direction. It excludes a permanent stall for runs meeting these conditions. It gives no wall-clock deadline or guarantee that a device timeout will never fire.

### Inputs and bounds

The [tensor declarations](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODLayoutTensor.lean) use the launch `B = Tensor.app a E lag`, trace `v`, polling graph `X` and schedule `dispatch`. All four theorems assume `v.state 0 = Pair.initial B` and `Follows v dispatch`.

| Capacity | Full Lean name | Equivalent input on `v, X, dispatch` |
| --- | --- | --- |
| Length | `Q1.OccurrenceDelivery.SourceCall.Choices.tensorAtLengthRawIff` | `RawInput` |
| Length | `Q1.OccurrenceDelivery.SourceCall.Choices.tensorAtLengthLowIff` | `LowInput` |
| Peer | `Q1.OccurrenceDelivery.SourceCall.Choices.tensorAtPeerRawIff` | `RawInput` |
| Peer | `Q1.OccurrenceDelivery.SourceCall.Choices.tensorAtPeerLowIff` | `LowInput` |

- **Length** requires `a.length 0 + a.length 1 ≤ 44739242`.
- **Peer** fixes `g` in `0…7`, a batch family `bs` and a capture `c` with `bs g = Tensor.batch a`. For every destination domain `d` and reader `r` it requires [`ReceiveKey.PeerPrefix`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODReceiveCardinality.lean) for `c.prefixes (d,r)` against `Budget.rows bs (E/16) d r` at `g`, and `((c.prefixes (d,r)).atPeer g).total ≤ 44739242`. This checks boundaries for source ranks `g` and `8+g`. There is no global length-sum premise here.

The [row limit](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODLayoutFits.lean) comes from `rows × 96 < 2^32` for each destination reader. Both routes recover the original batch, split each source at half its length rounded up, match every notification word to `B.words` and yield a capacity proof `fit` with `AtResult` and `FixedPosting`. Peer also yields `ReceiveKey.Counts` for every `d, r`.

### Interpreting the output

[`rawSufficient` or `lowSufficient`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODJointIssued.lean) gives [`FinishTest`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtFinishTest.lean) with a first finish `m`, terminal check and polling record. At [finish](verification/examples/deepep-dispatch-core/rdma-transport-v1/q1-progress-v1/ProgressResult.lean) both channels have completed, the modeled data and credit queues have drained and the state stays fixed. The tensor lemmas turn this into the output on the same `v, X`. Conversely, `Q1.OccurrenceDelivery.SourceCall.Choices.issuedOfOutput` recovers both input predicates from `AtResult` given the fit, cold start and `Follows`. Row counts alone would not suffice.

[`AtResult`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtCall.lean) fixes the finish and an established call. For **each** [posting](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-family-v1/lean/w2/W2Posting.lean) `q` (which issues are sent and when), it chooses a source map `H` and executions `Y, Z` **before** checking every cut `k ≥ m`. A cut is the model view at boundary `k`. The [observations](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODObservedScan.lean) locate each sent occurrence and preserve multiplicity up to permutation. [`ActualPairs` and `AtOutput`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtOutput.lean) supply index and weight reads at every visit and position and trace qualifying pairs at the same output position to one visit, its writers and values. [Qualifying reads](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODReadOrigin.lean) use the actual output addresses and non-initial sources. [`FixedPosting`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODFixedPosting.lean) keeps the same witnesses for `OnPosting` on every other graph satisfying the stated whole-graph consistency and `AllSteps` tests.

### Starting from an existing layout

`Q1.OccurrenceDelivery.SourceCall.Choices.materialized` takes a shared input `u`, [`Generated u total`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODLayoutSource.lean) and `selectedRows u total d r ≤ 44739242` for every `d, r`. Here `total` is a positive multiple of 16 with `total / 16 ≤ 1024` (16 to 16,384 experts). The input must have the prescribed expert intervals, legal live IDs and the masks computed from those IDs. With cold start, `Follows` and `RawInput` it yields one accepted bound `b` with `Poll.Misses.build v.origin b v.offer = v`, plus `AtResult` and `FixedPosting` on `X`. For every schedule `e` following **that same trace**, each pending actor gets a grant at or after its request (`Demand.Once`). For each graph `G`, `AtResult` on `G`, `RawInput` and `LowInput` on `G, e` are each equivalent to [`Poll.Stream v G`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-night-polling-v1/lean/model/NWPosting.lean). Changing graphs requires checking the new graph's cuts and samples.

## What remains open

**Does the original Hopper kernel implement the ordering used by the proof?** This is still open. Follow the record that rank 2 forwards to rank 1 in the [example](#follow-one-token). DeepEP uses Hopper’s Tensor Memory Accelerator (TMA) for bulk copies between global and shared memory. The three contracts below describe what a mapping from the CUDA implementation to the Lean model must justify. The [Lean theorem](#what-the-lean-root-proves) reasons within the model. H1–H3 are not additional hypotheses in its signature.

### H1 · When can the forwarder publish a TMA store?

**DeepEP.** The [forwarder](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L801-L828) loads the record into shared memory, waits on an `mbarrier`, then issues `tma_store_1d` to the NVLink (NVL) slot. It calls `tma_store_wait()` before publishing the NVL tail with a release store.

**The gap.** The [helper](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/utils.cuh#L384-L396) emits `cp.async.bulk.wait_group.read 0`. The [PTX definition of `.read`](https://docs.nvidia.com/cuda/archive/12.8.1/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-bulk-wait-group) covers completion of the copy’s source reads. That protects the source during the copy. Has every destination write also completed before the tail advertises the row? The read wait alone cannot answer that question.

**In Lean.** The model requires full completion. [`CopyJob` and `CopyLinks`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-evening-q1-family-v1/lean/model/EVVisitWait.lean) capture both read and full completion and order the destination writes before the drain and the drain before publication. [`Reused.buffer`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-am-family-v1/lean/model/AMJoinReuse.lean) orders that drain before the next fill. Deriving this stronger ordering from the original wait remains open.

### H2 · Which slot generation does the receiver’s TMA load see?

**DeepEP.** The [receiver](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L909-L945) acquires the NVL tail, reads `SourceMeta` with `ld_nc_global` and issues `tma_load_1d` for the payload. With [the default flags](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/setup.py#L75-L81), [`ld_nc_global`](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/utils.cuh#L171-L225) selects the volatile branch when `DISABLE_AGGRESSIVE_PTX_INSTRS` is defined. The payload travels through the [PTX async proxy](https://docs.nvidia.com/cuda/archive/12.8.1/parallel-thread-execution/index.html#async-proxy), a distinct memory access path.

**The gap.** After the ring wraps, the same address holds another row. Each reader needs a handoff from a publication covering the intended generation. A correct metadata read alone cannot establish what the TMA engine read. Waiting on the receiver’s `mbarrier` tells it when the incoming copy finished, without identifying which global write supplied the bytes.

**In Lean.** [`PortBirth`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-evening-q1-family-v1/lean/model/EVPortBirth.lean) ties the read to a covering tail publication, which may be later than the row’s own publication. [`CopyLinks` and `CopyReads`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-evening-q1-family-v1/lean/model/EVVisitWait.lean) connect the modeled reads to that row. The mapping must establish visibility for each ordinary reader and separately for the TMA issuer before the global read. A proxy fence after acquire and before the TMA load is one candidate for that handoff.

### H3 · When can a slot be overwritten after a TMA read?

**DeepEP.** Every [forwarder](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L781-L817) reads the RDMA slot’s destination mask. A hit triggers a TMA load and an `mbarrier` wait. A miss skips the copy. Even the forwarder for rank 0 in the example has read the mask. The [coordinator](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L821-L867) uses [shared volatile heads and retirement flags](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L457-L460) to decide how much RDMA credit to return.

**The gap.** A TMA wait in one warp cannot account for another warp’s mask read. The proof needs the last access of each reader to precede the head report or retirement that releases its claim on the slot. It must then carry that order through credit return to the next writer. The [NVL receiver’s head update](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L980-L990) is a separate reuse path.

**In Lean.** [`Paid` and `Payer`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-am-family-v1/lean/model/AMJoinPayer.lean) account for readers that copied and readers that skipped. [`Reused.input` and `Reused.peer`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-am-family-v1/lean/model/AMJoinReuse.lean) order the modeled RDMA and NVL accesses before reuse. The coordinator’s [scan condition](#four-conditions-on-the-execution) constrains its decisions. It cannot by itself establish memory ordering across addresses.

These gaps leave the hardware correspondence unresolved. They do not establish a bug. Applying the result to a deployment also requires justifying device scheduling and progress, the compiled instructions and multi-node NVSHMEM/IBGDA transport. The proof excludes arbitrary topologies and queue sizes, cached dispatch, low-latency dispatch and combine.

## Related work

Halo studies collective agreement, transport ordering and token recovery, with additional bounded checks for message loss and duplication. Its `token_conservation` and our `ListProofs.recover` both require correct delivery and reversible encoding on the sent items. Our tensor theorem derives these properties for a specific dispatch model under the [execution conditions](#four-conditions-on-the-execution). See the [side-by-side comparison](HALO.md) for examples, versions and limits.

## Quickstart

From the checkout root on Linux x86-64 or macOS arm64, run

```sh
python3 verify.py
```

Use CPython 3.9+. The script finds Lean 4.35.0 or downloads it with `curl` and `unzip`. It rebuilds and kernel-checks all 1,829 modules on CPU. Add `--reader` to check the five reader files and [regression tests](PROOF_MAP.md#try-to-break-the-claim) in the same build. Allow about an hour or more. See the [quickstart](QUICKSTART.md) for disk space, offline use and how to read the result.

## Experimental data

The N9 and Q1 examples below use synthetic inputs and observations from controlled experiments on two NVIDIA H20 GPUs. The experiments mapped 16 logical ranks onto two devices using peer access. They exercise selected paths in test harnesses, including instrumented and strengthened variants. This setup cannot establish multi-node network behavior.

- The [N9 archive declarations](verification/examples/deepep-dispatch-core/joint/lean-python-refinement-v1/progress/source-read-output/p1-acquire/N9P1Archive.lean) bind a test invocation to a kernel entry and PTX digest. They record routing metadata and access offsets. The fields named `indices` and `weights` in these rows are byte offsets. The test program generated payloads, scales and expert weights arithmetically.
- The [Q1 routing example](verification/examples/deepep-dispatch-core/rdma-transport-v1/native-composition-v1/lean/parents/ProgressRouted.lean) packs deterministic route bytes for 128 tokens on each of ranks 0 and 8. It illustrates one launch. The tensor theorems quantify over inputs satisfying the bounds above.
- Other imported modules include fixed test cases, instruction locations and selected observations of queues, reads and outputs. Run identifiers and digests distinguish captures and builds.

The package excludes raw captures, host logs and device images. The replay checks the Lean declarations and their proofs. It does not rerun the experiments.

## License

Copyright 2026 zyeric. The original work is licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) and [third-party notices](THIRD_PARTY_NOTICES.md) for attribution, the DeepEP MIT license and external components.
