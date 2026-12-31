import AMFinal
import AMClient
import AMSevenFields

/-! Pick a real row, source, landing, and receiver sample once.
All posting policies keep the same row. The second execution witnesses
a failure of full cause transport even with exactly the same outputs. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
open _root_.W2.Stream (Posting Ended byCut fetch)
open Entrance FieldOrder
open Independent (good B fits)
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
local notation "maskX" => _root_.W2.Mask.execution
local notation "bytes0" => Independent.payload.bytes
local notation "shared0" => Independent.payload

theorem mappedClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      Mapped z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ j, ∃ e : Ended good, e.last < m ∧ e.issue.d = 0 ∧ e.issue.r = 1 ∧
        e.issue.item.key B = (0,6) ∧ e.dest = (0,1,j) ∧
        ∃ a : Channel.Visit good e.issue.d m, a.endAt = e ∧
        ∀ p : Posting good,
          let s := _root_.W2.Stream.trace bytes0 h.cold p
          let R := steps shared0 h.cold p
          let X := least s R
          let Y := gapReverse shared0 h.cold p a.issue 7 8
          Running z p R X ∧ Queries m X ∧ Cell X m 0 1 0 6 j (.x 7) 26 ∧
          Separation shared0 h.cold p e ∧ Channel.FenceGap z p a ∧ Queries m Y ∧
          (∀ k, e.last < k → Readout p (maskX X (byCut s k)) e 26) ∧
          ∃ i, i < e.issue.start ∧
            let r := Channel.checkMask p e.issue.d e.issue.item.point.channel
              e.issue.item.source e.issue.r e.issue.item.ticket i
            Channel.Inspects r ∧ Channel.Inspected z p R X r ∧
            ¬ ∃ y, Channel.Image p z.source r y := by
  obtain ⟨m,h,first,base,accept,answer,_⟩ := client
  let z := W2.Rise.model shared0 fits h first.1
  have full := canonicalMapped base.endpoint
  let p₀ := Posting.now good
  have initial := (full.postings p₀).minimal.1
  obtain ⟨j,e,lt,d,r,key,dest,value⟩ :=
    (queries base.endpoint initial.table m (Nat.le_refl _)).2.2.1
  obtain ⟨a,eq⟩ := Channel.ended h.cold first.1 e
  refine ⟨m,h,first,full,accept,answer,j,e,lt,d,r,key,dest,a,eq,?_⟩
  intro p s R X Y
  have run := (full.postings p).minimal.1
  have gap := (full.postings p).fence e.issue.d a
  have val0 : e.issue.word bytes0 (.x 7) = 26 :=
    ((FieldOrder.atCut shared0 h.cold p₀ e lt).snapshot.route (.x 7)
      (.inr ⟨7,rfl,rfl⟩)).snapshot.loaded.symm.trans value
  have val1 : X.readValue (fetch p e (.x 7)) = 26 :=
    ((FieldOrder.atCut shared0 h.cold p e lt).snapshot.route (.x 7)
      (.inr ⟨7,rfl,rfl⟩)).snapshot.loaded.trans val0
  obtain ⟨i,early,hit⟩ := Channel.checkExists h.cold p e.issue
  exact ⟨run,queries base.endpoint run.table,⟨e,lt,d,r,key,dest,val1⟩,
    FieldOrder.separate shared0 h.cold p e,gap,queries base.endpoint gap.2.2.1.table,
    readout shared0 h.cold p e 26 val1,i,early,hit,run.masks _ hit,
    fun found => ((full.fixed.images p).domain _ |>.mp found).2 hit⟩

#assert_proof_axioms mappedClient
#print axioms mappedClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
