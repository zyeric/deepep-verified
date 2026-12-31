import W2PlusHosts

/-! In the generated queue, all fetches have the final local clock.
Remove all of them at once. The remaining sparse B events form a
past-closed and RF-backed set, still containing every hit and emit. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FetchCut
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Reference (Parts)
open W2PO W2PO.Sparse
open Chain (Channel Reader)
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000

def before {q : Q} : Q.Ev q → Prop
  | .fetch .. => False
  | _ => True

section Queue
variable {q : Q} {h : q.Valid} (t : Q.Plan h)

theorem bound (e : Q.Ev q) (live : before e) : (t.clock e).1 ≤ q.n := by
  cases e with
  | prior => exact Nat.zero_le _
  | post k => exact h.finite k
  | see a | pay a => exact a.property.2.1
  | poll k => exact (t.grant k).property.2.1
  | put i _ => exact Nat.le_of_lt i.isLt
  | load i _ | fill i _ | pull i _ | emit i _ => exact (h.partition i).2.1
  | fetch => exact False.elim live

theorem earlier (i j : Q.Ev q) (edge : t.lt i j) (live : before j) : before i := by
  cases i with
  | fetch i f =>
    have le := bound t j live
    change q.n + 1 < (t.clock j).1 ∨ q.n + 1 = (t.clock j).1 ∧ 1 < (t.clock j).2 at edge
    exact False.elim (by omega)
  | _ => exact True.intro

theorem written (i : Q.Ev q) (wr : Q.access i = .write) : before i := by
  cases i with
  | fetch => contradiction
  | _ => exact True.intro
end Queue

section Generated
variable {a : Channel} {h : a.Valid} {c : D} {p : a.Packing}

def Retained (z : a.Joint h c p) :=
  ∀ r i j, (z.e r).cause i j → before j → before i

theorem actual (h : a.Valid) (c : D) (p : a.Packing) (t : a.Clock)
    (ready : ∀ r, t.Timed c r) (later : Output.Evening.Model.Later t)
    (prior : D → Nat → Nat) (init : Reader → Q.Cell → Nat) :
    Retained (Output.Evening.Model.joint h c p t ready later prior init) := by
  intro r i j edge live
  exact earlier (Q.Credit.plan (Q.Record.valid (h.route r).sample.1)
    (h.route r).sample.2.2) i j edge live

theorem reindex {p' : a.Packing} (eq : p = p') {z : a.Joint h c p}
    (ok : Retained z) : Retained (Original.changePack eq z) := by
  cases eq
  exact ok
end Generated

theorem parts {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (d c : D) : Retained (Original.parts b (run b) d c) :=
  reindex (Original.packing b d c)
    (actual ((b d).plan.valid c) c ((b d).plan.packed c) ((b d).clock c)
      ((b d).timed c) ((b d).later c) (fun _ _ => 0) (fun _ _ => 0))

section Sparse
variable {p : D → Safe.Plan} {t : Parts p}
def component (t : Parts p) : ∀ tag, (Parts.family t tag).E → Prop
  | .ingress .. => fun _ => True
  | .queue .. => before

def kept (t : Parts p) (i : (W2PO.Sparse.raw t).E) := component t i.1 i.2

theorem closed (norm : Parts.Normalized t) (all : ∀ d c, Retained (t d c)) :
    W2.Full.ClosedSet (sparse norm).graph (kept t) := by
  constructor
  · intro i j edge live
    refine Hull.least (old := (W2PO.Sparse.raw t).x.cause) (edge := (sparse norm).edge)
      (fun a b => kept t b → kept t a) ?_ ?_
      (fun _ _ _ first last on0 => first (last on0)) edge live
    · rintro a b (lt|same)
      · exact False.elim (Nat.lt_irrefl 0 lt)
      cases same with
      | @both tag x y step =>
        cases tag with
        | ingress => exact fun _ => True.intro
        | queue d c r => exact all d c r x y step
    rintro _ _ ⟨_,_,_,_,_,rfl,rfl⟩ _
    exact True.intro
  rintro ⟨tag,x⟩ _ rd
  have wr := (sparse norm).valid.rfIsWrite (r := ⟨tag,x⟩) rd
  cases tag with
  | ingress => exact True.intro
  | queue d c r => exact written (((t d c).e r).readsFrom x) wr
end Sparse

#assert_proof_axioms bound
#assert_proof_axioms earlier
#assert_proof_axioms written
#assert_proof_axioms actual
#assert_proof_axioms reindex
#assert_proof_axioms parts
#assert_proof_axioms closed
#print axioms closed
end Q1.Progress.Output.Dispatch.Late.Night.AM.FetchCut
