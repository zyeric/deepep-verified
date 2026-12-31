import EVWireProject

/-! A strengthened publisher/consumer program. One fresh address per
destination with a nonempty fan-in. One release joins all incoming
operations. Its acquire precedes the destination. The two events appear
at the destination's cut. No RF, cause, or output-value oracle. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
open CommVerify.EventGraph (Program Execution Consistent Communication)
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {A D : Type} {P : Program A D Nat} {X : Execution A Nat}
    {R : A → A → Prop} {U : Nat → A → Prop} {k : Nat} {a b : A}

abbrev Index (R : A → A → Prop) := { b : A // ∃ a, R a b }

inductive Port (I : Type) where
  | put (j : I)
  | get (j : I)

def name {I : Type} : Port I → I
  | .put j | .get j => j

def wire (I : Type) : Program (Port I) I Nat where
  access
    | .put _ => .write
    | .get _ => .read
  address := name
  writeValue _ := 1
  programOrder _ _ := False
  release
    | .put _ => True
    | .get _ => False
  acquire
    | .put _ => False
    | .get _ => True
  scopeCompatible a b := name a = name b
  initializes _ := False

def send (R : A → A → Prop) (a : A) : Port (Index R) → Prop
  | .put j => R a j.val
  | .get _ => False

def take (R : A → A → Prop) : Port (Index R) → A → Prop
  | .put _, _ => False
  | .get j, b => j.val = b

abbrev Event (R : A → A → Prop) := A ⊕ Port (Index R)

def code (P : Program A D Nat) (R : A → A → Prop) :=
  Fuse.program P (wire (Index R)) (send R) (take R)

def front (U : Nat → A → Prop) (R : A → A → Prop) (k : Nat) (e : Port (Index R)) :=
  U k (name e).val

def cut (U : Nat → A → Prop) (R : A → A → Prop) := Fuse.live U (front U R)

local notation "atP" => _root_.W2.Mask.program (code P R) (cut U R k)
local notation "original" => _root_.W2.Mask.program P (U k)
variable {T : Execution (Event R) Nat}

theorem project (ok : Consistent atP T) : Consistent original (Fuse.dataPart T) :=
  Fuse.dataConsistent (P := P) (Q := wire (Index R)) (L := send R) (R := take R)
    (U := U) (V := front U R) (k := k) ok

theorem receipt (ok : Consistent atP T) (j : Index R) (live : U k j.val) :
    T.readsFrom (.inr (.get j)) = .inr (.put j) ∧
    T.readValue (.inr (.get j)) = 1 ∧
    T.cause (.inr (.put j)) (.inr (.get j)) := by
  have rd : (atP).access (.inr (.get j)) = .read := _root_.W2.Mask.rd.mpr ⟨live,rfl⟩
  have wr := (_root_.W2.Mask.wr.mp (ok.rfIsWrite rd)).2
  have same := ok.rfSameAddress rd
  have rf : T.readsFrom (.inr (.get j)) = .inr (.put j) := by
    cases eq : T.readsFrom (.inr (.get j)) with
    | inl a =>
      rw [eq] at same
      cases same
    | inr q =>
      rw [eq] at wr same
      cases q with
      | get => contradiction
      | put i => exact congrArg (fun t : Index R => Sum.inr (Port.put t)) (Sum.inr.inj same)
  have link := ok.directSyncCausal rd
  have val := ok.valueAgreement rd
  rw [rf] at link val
  exact ⟨rf,val,link ⟨live,True.intro⟩ ⟨live,True.intro⟩ ⟨live,live,rfl⟩⟩

theorem forces (ok : Consistent atP T) (left : U k a) (right : U k b)
    (request : R a b) : (Fuse.dataPart T).cause a b := by
  let j : Index R := ⟨b,a,request⟩
  have sync := (receipt ok j right).2.2
  have pub : (atP).programOrder (.inl a) (.inr (.put j)) := ⟨left,right,request⟩
  have use : (atP).programOrder (.inr (.get j)) (.inl b) := ⟨right,right,rfl⟩
  exact ok.causeTrans (ok.programOrderCausal pub) (ok.causeTrans sync (ok.programOrderCausal use))

theorem restrictProject (T : Execution (Event R) Nat) (k : Nat) :
    Fuse.dataPart (_root_.W2.Mask.execution T (cut U R k)) =
      _root_.W2.Mask.execution (Fuse.dataPart T) (U k) := rfl

#assert_proof_axioms project
#assert_proof_axioms receipt
#assert_proof_axioms forces
#assert_proof_axioms restrictProject
#print axioms forces
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
