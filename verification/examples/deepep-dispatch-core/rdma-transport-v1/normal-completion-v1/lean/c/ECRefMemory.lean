import ECSpans
import ECProvider

/-! Memory and operational semantics hold for every consistent execution
of the stronger reference program. The same read values select the dense
address and supply the actual operands. -/
namespace EveningC.Reference
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {cold : v.state 0 = Pair.initial B} {a : ∀ d, Bytes B d}
  {X : Execution (Event v n) Nat}
  (ok : Consistent (program (schedule cold n a)) X)


include ok

theorem ordinary (x : Row v d n) (t : Stage) :
    X.readValue ((mapping v d n).read x t) = Ideal.payload (a d) x t := by
  have rd : (program (schedule cold n a)).access ((mapping v d n).read x t) = .read := rfl
  rw [ok.valueAgreement rd,forced (r := (mapping v d n).read x t) (valid cold a n) ok rd]
  exact Ideal.data (a d) x t

theorem staged (x : Row v d n) (f : F) : X.readValue ((gear v d n).pull x f) = (a d).wire x f := by
  have rd : (program (schedule cold n a)).access ((gear v d n).pull x f) = .read := rfl
  rw [ok.valueAgreement rd,forced (r := (gear v d n).pull x f) (valid cold a n) ok rd]
  rfl

theorem semantic (d : D) : Effects (program (schedule cold n a)) X (mapping v d n) (gear v d n) (a d) := by
  constructor
  · exact fun x f => Ideal.data (a d) x (.rdma f)
  · intro x f
    rw [staged ok]
    have h (u : CommVerify.DeepEP.Normal.Use) :
        (program (schedule cold n a)).writeValue (peer (mapping v d n) x u.field) = (a d).wire x u.field :=
      Ideal.data (a d) x (.slot u)
    cases f with
    | x w => exact h (.x w)
    | domain => exact h (.domain 0)
    | mask => exact h (.mask 0)
    | idx k => exact h (.idx k)
    | weight k => exact h (.weight k)
  · intro x b
    rw [ordinary ok]
    exact Ideal.data (a d) x (.tile b)
  · intro x f
    simp only [ordinary ok,Ideal.payload]
    exact Ideal.data (a d) x (.output f)

omit ok in
theorem planes (cold : v.state 0 = Pair.initial B) (a : ∀ d, Bytes B d) (n : Nat) (d : D) :
    Layout (program (schedule cold n a)) (mapping v d n) := by
  intro t
  refine ⟨fun _ => rfl,fun x => Ideal.written x t,fun _ h => h,fun _ => rfl,fun _ => rfl,?_⟩
  exact fun x z wr same => .inr (writers (a d) x t z wr same)

theorem domainAt (l : ReceiverLane) (x : Row v d n) : domain X (mapping v d n) l x = x.item.source.val := by
  rw [domain,ordinary ok]
  exact CommVerify.DeepEP.Normal.Chain.Packed.domain _ _ _

theorem cells (d : D) : Memory cold (program (schedule cold n a)) X (mapping v d n) := by
  have full := planes cold a n d
  refine ⟨fun f => full (.rdma f),fun u => full (.slot u),fun b => full (.tile b),
    fun _ _ => rfl,fun _ _ => rfl,fun x f => Ideal.written x (.output f),
    fun _ _ h => h,fun x _ => ⟨0,_,position cold (domainAt ok 0) x,rfl⟩,?_,?_⟩
  · intro r r' k k' f f' eq
    exact Cell.output.inj (Addr.old.inj eq).2
  intro r k f z wr loc
  cases z with
  | old d' e =>
    change Addr.old d' (Ideal.address e) = Addr.old d (.output r k f) at loc
    obtain ⟨hd,addrEq⟩ := Addr.old.inj loc
    subst d'
    cases e with
    | get => contradiction
    | put z q =>
      change Ideal.access (Ideal.Op.put (v := v) (n := n) (d := d) z q) = .write at wr
      rw [Ideal.access] at wr
      split at wr
      · rename_i present
        obtain ⟨y,t,h,which⟩ := present
        change z = Cell.output r k f at addrEq
        subst z
        cases t <;> try contradiction
        rename_i g
        exact .inr ⟨y,g,by
          change Event.old _ (.put _ _) = Event.old _ (.put _ _)
          rw [which]⟩
      · contradiction
  | fill => contradiction
  | pull => contradiction
  | point => contradiction

omit ok in
theorem buffer (cold : v.state 0 = Pair.initial B) (a : ∀ d, Bytes B d)
    (n : Nat) (d : D) (X : Execution (Event v n) Nat) : Buffer (program (schedule cold n a)) X (gear v d n) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  exact fun x f z wr loc => .inr (.inl (fillWriters x f z wr loc))

#assert_proof_axioms ordinary
#assert_proof_axioms semantic
#assert_proof_axioms cells
#assert_proof_axioms buffer
end EveningC.Reference
