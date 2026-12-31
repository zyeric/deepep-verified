import EVPulse
import EAInterval

/-! One sequence of word observations before any completion or provider.
Only consecutive positive versions of the same word are issued in order.
The returned effective sample is part of the native trace interface. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

def Written (v : Pair.Trace B) (a : Node) := Writes v (clock a) a

theorem writeAt : Writes v n a ↔ clock a ≤ n ∧ Written v a := by
  cases a with
  | get => simp [Writes,Written]
  | put c w i => simp [Written,Writes,clock]

def Adjacent (v : Pair.Trace B) (n : Nat) (a b : Node) :=
  Writes v n a ∧ Writes v n b ∧ key a = key b ∧
    0 < clock a ∧ clock a < clock b ∧
    ¬ ∃ m, Writes v n m ∧ key a = key m ∧ clock a < clock m ∧ clock m < clock b

noncomputable def issuer (v : Pair.Trace B) (n : Nat) :=
  { Pulse.code v n with programOrder := Adjacent v n }

def part (v : Pair.Trace B) (X : Execution Node Nat) (n : Nat) :=
  _root_.W2.Mask.execution X (live v n n)

structure Stream (v : Pair.Trace B) (X : Execution Node Nat) : Prop where
  cuts : ∀ n, Consistent (issuer v n) (part v X n)
  samples : ∀ c w i l, AtRead (v.channel c) i w l →
    X.readValue (.get c w i l) = (v.channel c).values i w l

/-- A write seen by a load is a real strict version. The upper bound on
the *native* clipping excludes a write of the attempt itself. -/
theorem Stream.version (s : Stream v X) (ask : AtRead (v.channel c) i w l) :
    ∃ j, Birth (v.channel c) i w l j ∧
      X.readsFrom (.get c w i l) = .put c w j ∧
      X.cause (.put c w j) (.get c w i l) := by
  have ok := s.cuts (i+1)
  have rd : (issuer v (i+1)).access (.get c w i l) = .read :=
    Pulse.rd.mpr ⟨Nat.lt_succ_self _,ask⟩
  have wr : Writes v (i+1) (X.readsFrom (.get c w i l)) := Pulse.wr.mp (ok.rfIsWrite rd)
  have loc : key (X.readsFrom (.get c w i l)) = (c,w) := ok.rfSameAddress rd
  have val : number v (X.readsFrom (.get c w i l)) = (v.channel c).values i w l :=
    (ok.valueAgreement rd).symm.trans (s.samples c w i l ask)
  have edge : X.cause (X.readsFrom (.get c w i l)) (.get c w i l) :=
    (ok.directSyncCausal rd wr ⟨Nat.lt_succ_self _,ask⟩ loc).2.2
  cases rf : X.readsFrom (.get c w i l) with
  | get => rw [rf] at wr; contradiction
  | put d z j =>
    rw [rf] at wr loc val edge
    obtain ⟨hd,hz⟩ := Prod.mk.inj loc
    subst d z
    change w.value ((v.channel c).cut j) = (v.channel c).values i w l at val
    have le : j ≤ i := Nat.le_of_not_gt (fun lt => Nat.not_lt_of_le
      (Q1.Progress.Evening.Interval.upper _ _ _ _) (Nat.lt_of_lt_of_eq (wr.2 i lt) val))
    exact ⟨j,⟨le,val,fun t lt => Nat.lt_of_lt_of_eq (wr.2 t lt) val⟩,rfl,edge⟩

theorem Stream.history (s : Stream v X) (n : Nat) : Backed v n := by
  intro c i _ w l ask
  obtain ⟨j,g,_⟩ := s.version (c := c) ask
  exact ⟨j,g.earlier,g.value⟩

theorem Stream.sameVersion (s : Stream v X) (ask : AtRead (v.channel c) i w l) :
    X.readsFrom (.get c w i l) = source v (.get c w i l) := by
  obtain ⟨j,g,rf,_⟩ := s.version (c := c) ask
  exact rf.trans (Pulse.source_iff.mpr g).symm

theorem issued (ok : Consistent (issuer v n) X)
    (aa : Writes v n a) (bb : Writes v n b) (same : key a = key b)
    (pos : 0 < clock a) (lt : clock a < clock b) : X.cause a b := by
  suffices go : ∀ d : Nat, ∀ x y, Writes v n x → Writes v n y → key x = key y →
      0 < clock x → clock x < clock y → clock y - clock x = d → X.cause x y
    from go _ _ _ aa bb same pos lt rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x y wx wy addr positive step dist
    by_cases has : ∃ m, Writes v n m ∧ key x = key m ∧ clock x < clock m ∧ clock m < clock y
    · obtain ⟨m,wm,tag,lo,hi⟩ := has
      exact ok.causeTrans
        (ih (clock m - clock x) (by omega) x m wx wm tag positive lo rfl)
        (ih (clock y - clock m) (by omega) m y wm wy (tag.symm.trans addr)
          (Nat.lt_trans positive lo) hi rfl)
    exact ok.programOrderCausal ⟨wx,wy,addr,positive,step,has⟩

theorem chronology (ok : Consistent (issuer v n) X)
    (aa : Writes v n a) (bb : Writes v n b) (same : key a = key b)
    (lt : clock a < clock b) : X.coherence a b := by
  by_cases init : clock a = 0
  · exact ok.initializationCoherent (Pulse.wr.mpr aa) (Pulse.wr.mpr bb) same init
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  exact ok.causalWritesCoherent (Pulse.wr.mpr aa) (Pulse.wr.mpr bb) same
    (issued ok aa bb same (Nat.pos_of_ne_zero init) lt)

#assert_proof_axioms writeAt
#assert_proof_axioms Stream.version
#assert_proof_axioms Stream.history
#assert_proof_axioms Stream.sameVersion
#assert_proof_axioms issued
#assert_proof_axioms chronology
#print axioms Stream.history
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
