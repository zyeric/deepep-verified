import NWCells
import NWCausal
import NWOpen

/-! No successful future and no width bound in this interface.
A single X supplies every cut. A competing finite execution may be
chosen adversarially, even with another admissible posting policy. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F Q)
open _root_.W2.Stream (Posting Event prefixAt byCut)
open EveningC.SerialCut (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) {p : Posting v} {X : Execution (Event p) Nat}

abbrev Table := D → R → S → Nat → Nat → F → Nat → Prop

def specification (d : D) (r : R) (s : S) (t j : Nat) (f : F) (value : Nat) :=
  (Output.keys B d r)[j]? = some (s,t) ∧ Q.spec ((u.bytes d).input r) s t f = value

def Exact (k : Nat) (table : Table) :=
  (∀ d r s t j f a, table d r s t j f a ↔
    Has v k d r s t j ∧ Q.spec ((u.bytes d).input r) s t f = a) ∧
  (∀ d r s t j f a, table d r s t j f a →
    wants B d r s t ∧ j < (Output.keys B d r).length ∧ specification u d r s t j f a) ∧
  (∀ d r s t j f a, table d r s t j f a → ∀ b, table d r s t j f b → b = a) ∧
  (v.Finished k → table = specification u ∧
    ∀ d r s t f a, (∃ j, table d r s t j f a) ↔
      wants B d r s t ∧ Q.spec ((u.bytes d).input r) s t f = a)

theorem finite {k : Nat} (ok : Consistent (prefixAt u.bytes cold p k) X) :
    Exact (v := v) u k (Cell X k) := by
  refine ⟨fun _ _ _ _ _ _ _ => meaning ok,?_,?_,?_⟩
  · intro d r s t j f a hit
    obtain ⟨w,e,l,val⟩ := sound ok hit
    exact ⟨w,l,e,val⟩
  · intro d r s t j f a hit b hit'
    exact ((meaning ok).mp hit').2.symm.trans ((meaning ok).mp hit).2
  intro done
  refine ⟨?_,fun _ _ _ _ _ _ => publicCell ok done⟩
  funext d r s t j f a
  exact propext (full ok done)

local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
structure Run (X : Execution (Event p) Nat) : Prop where
  history : History u cold p X
  outputs : ∀ k, Exact (v := v) u k (Cell X k)
  invariant : ∀ k, ∀ q : Posting v, ∀ Y : Execution (Event q) Nat,
    Consistent (prefixAt u.bytes cold q k) Y → Cell X k = Cell Y k
  monotone : ∀ k n, k ≤ n → ∀ d r s t j f a,
    Cell X k d r s t j f a → Cell X n d r s t j f a
  stable : ∀ k, v.Finished k → ∀ n, k ≤ n → Cell X k = Cell X n
  index : ∀ k n d r s t j f a s' t' i g b,
    Cell X k d r s t j f a → Cell X n d r s' t' i g b → ((s,t) = (s',t') ↔ j = i)

theorem fromHistory (h : History u cold p X) : Run u cold X := by
  have every (k) : Exact (v := v) u k (Cell X k) := finite u cold (X := _root_.W2.Mask.execution X (byCut sch k)) (h.valid k)
  refine ⟨h,every,?_,?_,?_,?_⟩
  · intro k q Y good
    funext d r s t j f a
    exact propext (((every k).1 d r s t j f a).trans (meaning good).symm)
  · intro k n le d r s t j f a hit
    exact keep (X := _root_.W2.Mask.execution X (byCut sch k)) (Y' := _root_.W2.Mask.execution X (byCut sch n)) (h.valid k) (h.valid n) le hit
  · intro k done n le
    exact ((every k).2.2.2 done).1.trans
      ((every n).2.2.2 (Native.persists v cold done le)).1.symm
  intro k n d r s t j f a s' t' i g b left right
  exact oneRow (((every k).1 _ _ _ _ _ _ _).mp left).1 (((every n).1 _ _ _ _ _ _ _).mp right).1

theorem proveRun (ok : Consistent (program sch) X) : Run u cold X :=
  fromHistory u cold (historyOf u cold p ok)

theorem onActive (ok : Consistent (_root_.W2.Mask.program (program sch)
    (_root_.W2.Stream.active sch)) X) : Run u cold X :=
  fromHistory u cold (activeHistory u cold p ok)

theorem allRuns :
    OpenRun u v cold ∧ ∀ q : Posting v,
      let s := _root_.W2.Stream.trace u.bytes cold q
      Consistent (program s) (execution s) ∧ Run u cold (execution s) ∧
      (∀ Y, Consistent (program s) Y → Run u cold Y) ∧
      (∀ X, Consistent (_root_.W2.Mask.program (program s) (_root_.W2.Stream.active s)) X →
      Run u cold X) ∧
    ∀ k Y, Consistent (prefixAt u.bytes cold q k) Y → Exact (v := v) u k (Cell Y k) := by
  refine ⟨openRun u cold,?_⟩
  intro q
  have ok := (witness u cold q).1
  exact ⟨ok,proveRun u cold ok,fun _ => proveRun u cold,fun _ => onActive u cold,fun _ _ => finite u cold⟩

#assert_proof_axioms finite
#assert_proof_axioms fromHistory
#assert_proof_axioms onActive
#assert_proof_axioms proveRun
#assert_proof_axioms allRuns
#print axioms allRuns
end Q1.Progress.Output.Dispatch.Late.Night
