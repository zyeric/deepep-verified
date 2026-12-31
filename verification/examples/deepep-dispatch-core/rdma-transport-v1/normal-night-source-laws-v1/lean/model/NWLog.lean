import NWBook

/-! A finite control log is produced from the raw samples and word issue
order. It is separate from the arbitrary mixed execution under test.
Anchors consult only release-to-load causality, addresses and clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

structure Tape (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) : Prop where
  valid : Consistent (issuer v n) X
  sampled : ∀ r, Reads v n r → X.readValue r = number v r

theorem Stream.tape (s : Stream v X) (n : Nat) : Tape v n (part v X n) := by
  refine ⟨s.cuts n,?_⟩
  intro r read
  cases r with
  | put => exact False.elim read
  | get d z i l => exact s.samples d z i l read.2

theorem serialTape (h : Backed v n) : Tape v n (serial v n) :=
  ⟨serialValid h,fun _ _ => rfl⟩

theorem Tape.history (s : Tape v n X) : Backed v n := by
  intro c i earlier w l ask
  have read : Reads v n (.get c w i l) := ⟨earlier,ask⟩
  have rd : (issuer v n).access (.get c w i l) = .read := Pulse.rd.mpr read
  have wr : Writes v n (X.readsFrom (.get c w i l)) := Pulse.wr.mp (s.valid.rfIsWrite rd)
  have loc : key (X.readsFrom (.get c w i l)) = (c,w) := s.valid.rfSameAddress rd
  have val : number v (X.readsFrom (.get c w i l)) = (v.channel c).values i w l :=
    (s.valid.valueAgreement rd).symm.trans (s.sampled _ read)
  cases rf : X.readsFrom (.get c w i l) with
  | get => rw [rf] at wr; contradiction
  | put d z j =>
    rw [rf] at wr loc val
    obtain ⟨hd,hz⟩ := Prod.mk.inj loc
    subst d z
    change w.value ((v.channel c).cut j) = (v.channel c).values i w l at val
    have le : j ≤ i := Nat.le_of_not_gt (fun lt => Nat.not_lt_of_le
      (Q1.Progress.Evening.Interval.upper _ _ _ _) (Nat.lt_of_lt_of_eq (wr.2 i lt) val))
    exact ⟨j,le,val⟩

theorem tape_iff (v : Pair.Trace B) (n : Nat) :
    (∃ X, Tape v n X) ↔ Backed v n :=
  ⟨fun ⟨_,t⟩ => t.history,fun h => ⟨_,serialTape h⟩⟩

private theorem unique (aa : Writes v n a) (bb : Writes v n b)
    (same : key a = key b) (eq : number v a = number v b) : a = b := by
  cases a with
  | get => exact False.elim aa
  | put c w i =>
    cases b with
    | get => exact False.elim bb
    | put d z j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have lt := Nat.le_of_not_gt (fun lt => (Nat.ne_of_lt (aa.2 j lt)) eq.symm)
      have gt := Nat.le_of_not_gt (fun gt => (Nat.ne_of_lt (bb.2 i gt)) eq)
      exact congrArg (Node.put c w) (Nat.le_antisymm lt gt)

theorem Tape.synchronizes (s : Tape v n X) (read : Reads v n r) :
    X.readsFrom r = source v r ∧ X.cause (source v r) r := by
  obtain ⟨wr,loc,num,_⟩ := Pulse.backed s.history read
  have rd : (issuer v n).access r = .read := Pulse.rd.mpr read
  have used : Writes v n (X.readsFrom r) := Pulse.wr.mp (s.valid.rfIsWrite rd)
  have same : key (X.readsFrom r) = key r := s.valid.rfSameAddress rd
  have rf := unique used wr (same.trans loc.symm)
    ((s.valid.valueAgreement rd).symm.trans ((s.sampled _ read).trans num))
  have hit := s.valid.directSyncCausal rd used read same
  rw [rf] at hit
  exact ⟨rf,hit⟩

def Anchor (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) (a r : Node) :=
  Writes v n a ∧ Reads v n r ∧ key a = key r ∧ X.cause a r ∧
    ∀ b, Writes v n b → key b = key r → X.cause b r → clock b ≤ clock a

theorem Tape.anchor (s : Tape v n X) (read : Reads v n r) :
    Anchor v n X (source v r) r := by
  obtain ⟨wr,loc,_⟩ := Pulse.backed s.history read
  obtain ⟨rf,edge⟩ := s.synchronizes read
  refine ⟨wr,read,loc,edge,?_⟩
  intro b wb same hit
  apply Nat.le_of_not_gt
  intro lt
  have rd : (issuer v n).access r = .read := Pulse.rd.mpr read
  apply s.valid.noOlderSource rd hit
  rw [rf]
  exact chronology s.valid wr wb (loc.trans same.symm) lt

theorem Tape.anchor_iff (s : Tape v n X) :
    Anchor v n X a r ↔ Reads v n r ∧ a = source v r := by
  constructor
  · rintro ⟨wa,read,same,hit,bound⟩
    obtain ⟨ws,_,loc,edge,last⟩ := s.anchor read
    exact ⟨read,Pulse.writerKey wa ws (same.trans loc.symm)
      (Nat.le_antisymm (last a wa same hit) (bound _ ws loc edge))⟩
  rintro ⟨rd,rfl⟩
  exact s.anchor rd

theorem Tape.positive (s : Tape v n X) (wr : Writes v n a) (rd : Reads v n r)
    (loc : key a = key r) (pos : 0 < clock a) :
    X.cause a r ↔ clock a ≤ clock (source v r) := by
  obtain ⟨ws,_,same,edge,bound⟩ := s.anchor rd
  refine ⟨bound _ wr loc,?_⟩
  intro le
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · exact s.valid.causeTrans (issued s.valid wr ws (loc.trans same.symm) pos lt) edge
  rw [Pulse.writerKey wr ws (loc.trans same.symm) eq]
  exact edge

#assert_proof_axioms Stream.tape
#assert_proof_axioms serialTape
#assert_proof_axioms Tape.history
#assert_proof_axioms tape_iff
#assert_proof_axioms unique
#assert_proof_axioms Tape.synchronizes
#assert_proof_axioms Tape.anchor
#assert_proof_axioms Tape.anchor_iff
#assert_proof_axioms Tape.positive
#print axioms Tape.positive
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
