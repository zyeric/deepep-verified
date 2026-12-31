import W2POSparseDevice
import DNative

/-! Facts about the actual Entrance.run from EBUse and EBGraph.
Its Mem plane has empty cause (RF remains present) and names its
selected token. Its queue serializes an emit before a later wrap put. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Chain (Channel Reader ByteIx)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

theorem queueLate {q : Q} {h : q.Valid} (t : Q.Plan h) (i j : q.I) (f k : F)
    (step : i.val + q.capacity ≤ j.val) : t.lt (.emit i f) (.put j k) := by
  have bound := (h.partition i).2.2.1
  have lt : i.val < q.n := i.isLt
  simp only [Q.Plan.lt,Q.Plan.clock]
  omega

section Native
variable {a : Channel} {h : a.Valid} {c : D} {p : a.Packing}

structure Native (u : a.Joint h c p) : Prop where
  quiet : ∀ s i j, ¬ (u.flow.graph s).x.cause i j
  coded : ∀ s, ∃ tag : u.flow.E s → Nat,
    ∀ r i b, tag ((u.flow.graph s).take r true i b) = i.val
  advance : ∀ r, ∀ i j : (a.queue r).I, ∀ f k, i.val + (a.queue r).capacity ≤ j.val →
    (u.e r).cause (.emit i f) (.put j k)
  taken : ∀ s r i b, (u.flow.graph s).p.access
    ((u.flow.graph s).take r true i b) ≠ .write
  causalRF : ∀ r e, Q.access e = .read → (u.e r).cause ((u.e r).readsFrom e) e

theorem generated (h : a.Valid) (c : D) (p : a.Packing) (t : a.Clock)
    (ready : ∀ r, t.Timed c r) (later : Output.Evening.Model.Later t) (prior : D → Nat → Nat)
    (init : Reader → Q.Cell → Nat) :
    Native (Output.Evening.Model.joint h c p t ready later prior init) := by
  constructor
  · exact fun _ _ _ e => e
  · intro s
    let tag : a.Mem s → Nat
      | .take _ _ i _ => i.val
      | _ => 0
    exact ⟨tag,fun _ _ _ => rfl⟩
  · intro r i j f k step
    let valid := Q.Record.valid (h.route r).sample.1
    let credit := Q.Credit.plan valid (h.route r).sample.2.2
    exact queueLate credit i j f k step
  · exact fun _ r i b => Chain.Channel.Mem.nw r true i b
  · intro r i rd
    let valid := Q.Record.valid (h.route r).sample.1
    let credit := Q.Credit.plan valid (h.route r).sample.2.2
    exact (credit.basic (r := i) rd).2.2

theorem repack {p' : a.Packing} (eq : p = p') {u : a.Joint h c p}
    (actual : Native u) : Native (Original.changePack eq u) := by
  cases eq
  exact actual

theorem Native.identify {u : a.Joint h c p} (actual : Native u)
    {s t : D} (same : s = t) {r : Reader} {i : a.T s} {j : a.T t} {b e : ByteIx}
    (eventEq : HEq ((u.flow.graph s).take r true i b) ((u.flow.graph t).take r true j e)) :
    i.val = j.val := by
  subst t
  obtain ⟨tag,code⟩ := actual.coded s
  exact (code r i b).symm.trans ((congrArg tag (eq_of_heq eventEq)).trans (code r j e))

theorem selected_inj (h : a.Valid) {r : Reader} {i j : (a.queue r).I}
    (same : a.selectedAt r i = a.selectedAt r j) : i = j := by
  obtain ⟨_,_,is,it⟩ := (h.route r).position i
  obtain ⟨_,_,js,jt⟩ := (h.route r).position j
  unfold Chain.Channel.selectedAt at same
  rw [same] at is it
  exact (Q.Record.valid (h.route r).sample.1).route.unique i j (is.symm.trans js)
    (.inl (it.symm.trans jt))
end Native

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u)

theorem nativeParts (d c : D) : Native (Original.parts b (run b) d c) :=
  repack (Original.packing b d c)
    (generated ((b d).plan.valid c) c ((b d).plan.packed c) ((b d).clock c)
      ((b d).timed c) ((b d).later c) (fun _ _ => 0) (fun _ _ => 0))

#assert_proof_axioms queueLate
#assert_proof_axioms generated
#assert_proof_axioms repack
#assert_proof_axioms Native.identify
#assert_proof_axioms selected_inj
#assert_proof_axioms nativeParts
#print axioms nativeParts
end Q1.Progress.Output.Dispatch.W2PO.Sparse
