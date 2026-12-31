import BSerial

/-! The finite past is enough. No equality of schedulers or fairness
on the two suffixes is required. Only actual attempts strictly before
the boundary are identified, including their request parameters. -/
namespace Q1.Progress.Native.Joint

structure CommonPast {a : Input} (u v : Run a) (N : Nat) : Prop where
  states : ∀ i, i ≤ N → u.state i = v.state i
  offers : ∀ i, i < N → u.offer i = v.offer i

theorem samePast {B : Launch} {u v : Pair.Trace B} {N : Nat}
    (left : u.state 0 = Pair.initial B) (right : v.state 0 = Pair.initial B)
    (saved : tape u.offer N = tape v.offer N) (c : D) :
    CommonPast (u.channel c) (v.channel c) N :=
  ⟨fun i le => congrFun (agrees left right saved i le).2 c,
    fun i lt => congrArg (fun o : Choice => o.atChannel c) (firstPart left right saved i lt)⟩

namespace CommonPast
variable {a : Input} {u v : Run a} {d : D} {r : R} {s : S} {N i t q : Nat}

theorem symm (e : CommonPast u v N) : CommonPast v u N :=
  ⟨fun j h => (e.states j h).symm, fun j h => (e.offers j h).symm⟩

theorem earlier (e : CommonPast u v N) (le : i ≤ N) : CommonPast u v i :=
  ⟨fun j h => e.states j (Nat.le_trans h le), fun j h => e.offers j (Nat.lt_of_lt_of_le h le)⟩

theorem cold (e : CommonPast u v N) (start : u.state 0 = World.initial a) :
    v.state 0 = World.initial a := by rw [← e.states 0 (Nat.zero_le _),start]

theorem sites (e : CommonPast u v N) (lt : i < N) : u.site i = v.site i :=
  congrArg Attempt.site (e.offers i lt)

theorem loads (e : CommonPast u v N) (lt : i < N) : u.values i = v.values i := by
  rw [Run.values,e.states i (Nat.le_of_lt lt),e.offers i lt]; rfl

theorem events (e : CommonPast u v N) (lt : i < N) (d r) :
    u.event d r i = v.event d r i := by
  rw [Run.event,e.states i (Nat.le_of_lt lt),e.sites lt,e.loads lt]; rfl

theorem request (e : CommonPast u v N) (lt : i < N) {w}
    (ask : CreditBridge.Request u d s w i) : CreditBridge.Request v d s w i := by
  rw [sameRequest,e.states i (Nat.le_of_lt lt),e.offers i lt] at ask
  exact sameRequest.mpr ask

theorem packed (e : CommonPast u v N) (lt : i < N)
    (pack : CreditBridge.Pack u s t i) : CreditBridge.Pack v s t i := by
  rw [← samePack,e.states i (Nat.le_of_lt lt),e.states (i+1) lt] at pack
  exact pack

theorem marked (e : CommonPast u v N) (lt : i < N)
    (mark : CreditBridge.Mark u d s i q) : CreditBridge.Mark v d s i q := by
  rw [← sameMark,e.states i (Nat.le_of_lt lt),e.states (i+1) lt] at mark
  exact mark

theorem occur (e : CommonPast u v N) (lt : i < N) {stage}
    (obs : Occurrence u d r s q stage i) : Occurrence v d r s q stage i := by
  rw [Occurrence,e.events lt] at obs
  exact obs

#assert_proof_axioms samePast
#assert_proof_axioms symm
#assert_proof_axioms earlier
#assert_proof_axioms cold
#assert_proof_axioms sites
#assert_proof_axioms loads
#assert_proof_axioms events
#assert_proof_axioms request
#assert_proof_axioms packed
#assert_proof_axioms marked
#assert_proof_axioms occur
end CommonPast
end Q1.Progress.Native.Joint
