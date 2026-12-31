import ECWholePath
import ECReuseCompatibility

/-! At a prefix the same event graph supplies all fields and exact
addresses without requiring a consumed representative for every landing
writer. At termination that extra condition follows from the control run,
so the original strict provider is recovered on the very same graph. -/
namespace EveningC.Whole
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Use)
open CommVerify.EventGraph
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
  (cold : v.state 0 = Pair.initial B) (a : ∀ d, Bytes B d)
local notation "s0" => merged cold n a
local notation "p0" => program (merged cold n a)
local notation "y0" => execution (merged cold n a)
local notation "m0" => mapping v d n
local notation "w0" => gear v d n

def right : Stage → Prop
  | .rdma _ => False
  | _ => True

theorem planes (t : Stage) (away : right t) : Plane p0 m0 t := by
  have labels (x : Row v d n) :
      (m0).read x t = Sum.inr ((Reference.mapping v d n).read x t) ∧
      (m0).writer x t = Sum.inr ((Reference.mapping v d n).writer x t) ∧
      (m0).addr (cell x t) = Sum.inr (.old d (cell x t)) := by
    cases t <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
  constructor
  · intro x
    cases t <;> first | contradiction | rfl
  · intro x
    cases t <;> first | contradiction | exact Ideal.written x _
  · exact fun _ h => h
  · intro x
    cases t <;> first | contradiction | rfl
  · intro x
    cases t <;> first | contradiction | rfl
  intro x e wr loc
  rw [(labels x).2.2] at loc
  cases e with
  | inl => contradiction
  | inr e =>
    obtain ⟨y,eq,rfl⟩ := Reference.writers (a d) x t e (active cold a wr) (Sum.inr.inj loc)
    exact .inr ⟨y,eq,(labels y).2.1.symm⟩

theorem mapped (t : Stage) (away : right t) : Partial.Mapped p0 m0 t := by
  have h := planes (d := d) (n := n) cold a t away
  exact ⟨h.reader,h.writer,h.regular,h.load,h.store⟩

theorem dense (n : Nat) (d : D) :
    Partial.Dense cold (program (merged cold n a)) (execution (merged cold n a))
      (mapping v d n) := by
  have old := Reference.cells (Reference.consistentAt cold a n) d
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun x f => Ideal.written x (.output f),fun _ _ h => h,
    ?_,?_,?_⟩
  · intro x f
    obtain ⟨l,k,eq,loc⟩ := old.stores x f
    exact ⟨l,k,eq,congrArg Sum.inr loc⟩
  · intro r s j k f g eq
    exact old.unique r s j k f g (Sum.inr.inj eq)
  intro r k f z wr loc
  cases z with
  | inl => contradiction
  | inr e =>
    rcases old.writers r k f e (active cold a wr) (Sum.inr.inj loc) with ini | ⟨x,g,rfl⟩
    · exact .inl ini
    exact .inr ⟨x,g,rfl⟩

theorem prefixAt (n : Nat) (d : D) :
    Partial.Prefix v n (a d) (program (merged cold n a)) (execution (merged cold n a))
      (mapping v d n) (gear v d n) (sites v d n) := by
  have orig := Reference.semantic (Reference.consistentAt cold a n) d
  refine ⟨flight cold a n d,paths cold a n d,landing cold n a d,credit cold n a d,
    raw cold n a d,fun _ _ => rfl,fun u => mapped cold a (.slot u) trivial,
    .inr (fun u => planes cold a (.slot u) trivial),fun b => mapped cold a (.tile b) trivial,
    ?_,dense cold a n d,orig.transmit,orig.stage,orig.emit⟩
  intro x b z wr loc
  have tile := planes (d := d) (n := n) cold a (.tile b) trivial
  exact (tile.cover x z wr (loc.trans (tile.load x))).imp_right Or.inl

theorem complete (done : Done v n) (d : D) :
    Provider v n (a d) p0 y0 (mapping v d n) (gear v d n) := by
  have h := prefixAt cold a n d
  have out := h.dense
  refine ⟨h.flight,⟨?_,fun u => planes cold a (.slot u) trivial,
    fun b => planes cold a (.tile b) trivial,out.fetch,out.destination,out.emit,out.regular,
    out.stores,out.unique,out.writers⟩,h.links,⟨fun x f => (h.incoming x f).stored,
    h.transmit,h.stage,h.emit⟩⟩
  intro f
  exact h.landing.terminal cold done (fun x => h.lookup x f)

include cold in
theorem simultaneous (n : Nat) :
    ∃ (E A : Type) (P : Program E A Nat) (X : Execution E Nat)
      (m : ∀ d, Direct.Map v d n E A) (w : ∀ d, Gear v d n E A) (z : D → Reuse.Sites E),
      (∀ d, Partial.Prefix v n (a d) P X (m d) (w d) (z d)) ∧
      (Done v n → ∀ d, Provider v n (a d) P X (m d) (w d)) :=
  ⟨Ev v n,Loc,program (merged cold n a),execution (merged cold n a),fun d => mapping v d n,
    fun d => gear v d n,fun d => sites v d n,prefixAt cold a n,complete cold a⟩

#assert_proof_axioms prefixAt
#assert_proof_axioms complete
#assert_proof_axioms simultaneous
#print axioms simultaneous
end EveningC.Whole
