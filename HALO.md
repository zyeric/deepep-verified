# Halo and deepep-verified: who proves delivery?

[Overview](README.md) · [Proof map](PROOF_MAP.md) · [Execution assumptions](README.md#four-conditions-on-the-execution)

**Both projects model weights. Both use the same recovery argument.** The difference is how that argument connects to a protocol. Halo specifies what a backend must deliver and checks several aspects of transport separately. Here we prove that the rows observed in one particular protocol model meet the delivery specification, under explicit conditions on the run.

## Compare the two recovery lemmas first

Halo’s [`DeepEP.token_conservation`](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/DeepEP/TransportRefinement.lean#L38-L52) corresponds most closely to our [`ListProofs.recover`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODList.lean). Both take two facts and give two conclusions. Halo removes padding and flattens batches first. Our lemma takes the resulting kind of lists directly.

| | Question | Mathematical statement |
| --- | --- | --- |
| Premise 1 · delivery | Did the receiver get exactly the encoded items, allowing reordering but preserving repetitions? | `received ≈ map encode sent` |
| Premise 2 · left inverse | For each item actually sent, does decoding its encoding recover that item? | `decode (encode x) = x` for each `x` in `sent` |
| Conclusion | Do we recover all the selections, with the same count? | `map decode received ≈ sent` and `length received = length sent` |

Here `≈` means a permutation. An item is **one expert selection**. A single token may contribute several items to one receiver row.

### Two different ways to go wrong

In the [worked example](README.md#follow-one-token), rank 1 owns experts 4–7. Follow two selections of the same token. Write just the expert and weight, keeping the token and destination fixed. Encode a global expert by subtracting 4. Decode a local expert by adding 4.

```text
sent                  encoded for rank 1       decoded
(6, 20), (7, 30)  →  (2, 20), (3, 30)     →  (6, 20), (7, 30)
```

| What changed? | Delivery | Left inverse | Why? |
| --- | --- | --- | --- |
| Receive (3, 30), (2, 20) | Yes | Yes | Both complete pairs arrived, in reverse order. |
| Receive (2, 30), (3, 20) | **No** | Yes | The decoder still undoes the encoder. The pair (2, 20) never arrived. |
| Receive (2, 20), (3, 30), but decode by adding 5 | Yes | **No** | Both pairs arrived intact. Expert 6 now comes back as 7. |

All three cases have the same count. The first row describes reordering a list of messages, not swapping TopK positions within a tensor. The decoder here is a mathematical way to recover a global expert ID. This example makes no claim about executing a combine kernel.

Halo’s [`Occurrence`](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/DeepEPSpec.lean#L120-L132) includes origin, token, expert and **integer weight**. Its `Handle` accepts an arbitrary wire type and two functions. The name `inverse` alone gives no guarantee about the function. The arithmetic above illustrates one possible handle. Our [specification](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODSpec.lean) uses a destination-dependent offset and 32-bit weight patterns. It also proves a permutation with the TopK position attached before erasing that position.

## Does another Halo result provide those two premises?

**We found no general construction of either premise from a DeepEP execution in [this revision](https://github.com/parcadei/halo-ptx-verifier/tree/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c).** Halo’s own [scope statement](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/reports/deepep_transport_audit.md#L36-L47) assigns exactly-once delivery and the visibility edge to the backend. Here is how the [seven audited propositions](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/FrozenSpecs.lean#L18-L59) relate to the question.

| Halo result | What it establishes | Connection to delivery |
| --- | --- | --- |
| [`max_neg_consensus_iff_all_equal`, `coordinated_refusal_no_hang`](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/DeepEP/CollectiveAgreement.lean#L20-L78) | Given a roster and completed vote, ranks agree on admission with a common key and adequate capacity, or all refuse. | Prevents a split decision. The decision precedes the data transfer. |
| [`no_read_before_publish`, `no_overwrite_before_retire`, `reservation_within_capacity`](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/DeepEP/TransportRefinement.lean#L11-L36) | For any generation of a legal channel trace, observation follows publication and signaling, reuse follows retirement, and reservations fit. | [Trace events](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/DeepEPSpec.lean#L77-L118) record phases and identities. They carry no selection list or decoder. Changing the received list leaves the trace unchanged. |
| [`token_conservation`](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/DeepEP/TransportRefinement.lean#L38-L52) | Recovery for any wire representation meeting both premises. | Its inputs include the two proofs. The [audit](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/Audit.lean#L5-L46) checks the theorem’s type and axioms. |
| [`local_flush_insufficient`](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/deepep_lean/DeepEP/TransportRefinement.lean#L54-L63) | A local flush can be followed by a stale read in a weak transport model. | Explains why a backend must supply more than local completion. |

### What about the solver and PTX work?

Halo’s [bounded Z3 checker](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/src/halo_verifier/deepep_checker.py#L67-L99) checks received and recombined **route indices**. Its [example](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/src/halo_verifier/deepep_checker.py#L190-L272) uses two ranks, one slot and two generations. In the synchronized case, the two active receive indices must be 0 and 1 in either order. Recombination must use each once. A [negative test](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/tests/test_ext_deepep.py#L52-L69) duplicates one index and drops the other without changing the count. The [reported results](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/reports/deepep_transport_audit.md#L16-L34) detect this fault. The check counts indices referring to weighted routes. It does not independently read back weight values or prove a decoder law for arbitrary inputs.

We also checked the other Lean suites and Python sources. [Routing descent](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/lean_certs/HaloCerts/RoutingDescent.lean), [consensus](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/lean_certs/HaloCerts/EPConsensus.lean) and the [PTX inventory](https://github.com/parcadei/halo-ptx-verifier/blob/9fe4e5a0cd816abdd62e8bee098a8d6251771b9c/reports/proofcore_24row_inventory.md) cover related questions, including MoE gather and histogram kernels. We found no link from them to a concrete DeepEP handle and received lists satisfying the two premises.

## Where our model obtains the premises

1. **Left inverse comes from routing.** [`inverse`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODPartition.lean) uses the expert partition. The chosen rank owns the expert, so subtracting that rank’s offset and adding it back preserves the global ID. Token identity and weight bits pass through unchanged.
2. **Delivery comes from the receiver rows.** [`rowsOK`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODRows.lean) proves unique destination/token keys, exactly the required keys, and the expected index and weight at each position. [`deliver`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODDelivery.lean) converts those facts and routing into the permutation and applies the recovery lemma. [`deliveryAt`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODReference.lean) connects this argument to the rows observed after completion.
3. **Completion comes from conditions on that same run.** Read [`Q1.OccurrenceDelivery.SourceCall.Choices.tensorAtLengthRawIff`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODJointRealize.lean) from right to left. Besides valid tensors, the length bound, a cold start and a matching worker schedule, it needs a [polling graph, service of persistent requests, recurring miss quotas and a coordinator scan condition](README.md#four-conditions-on-the-execution). [`AtResult`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtCall.lean) supplies a first finish and [`ObservedCut.delivery`](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODObservedScan.lean) at every cut from then on. The [output proof](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODAtOutput.lean) ties index and weight reads to the same visit.

**Scope matters.** Halo uses DeepEP `af9a040` and NCCL 2.31.2 as API references. It covers collective refusal and generic wire formats that our tensor theorem does not address. We model [DeepEP V1 at `9af0e0d0`](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/internode.cu#L378-L990) for [one peer index, two channels and four-slot rings](README.md#model-and-inputs). The length variant bounds the two source lengths together by 44,739,242. We have no proved translation between the models. Neither result establishes [correctness on a physical multi-node system](README.md#what-remains-open).

## Version pins

Halo commit `9fe4e5a0cd816abdd62e8bee098a8d6251771b9c`. The following SHA-256 digests identify the local sources and their full replay inputs independently of changes to the documentation.

| File | SHA-256 |
| --- | --- |
| [ODJointRealize.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODJointRealize.lean) | `dc7fa5caa088db32cab3ac8e40e0008f500611ac5a108b73267962bdff8b9c56` |
| [ODSpec.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/model/ODSpec.lean) | `17992e81808adef56f4d3ff8adad18ff58abee79d4d499352d9a12aa205398c1` |
| [Linux manifest](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/sources.joint-realize-linux.json) | `67ce82e7b4c41811168c267e027215535f6998150cb75300c14c5a15744a1d08` |
| [macOS manifest](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/sources.joint-realize-darwin.json) | `33d1021b4953b78458368d1aba576b418d8059daf74f1b33c696a78a92e4293a` |
