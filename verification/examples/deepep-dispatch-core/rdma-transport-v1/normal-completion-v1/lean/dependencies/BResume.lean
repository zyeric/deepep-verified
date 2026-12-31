import BClosed

/-! A compatible partial scan can be resumed using fresh attempts.
Exited scanners require no restriction on their saved private fields. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {v w : Pair.Trace B} {p : List Choice} {z : Pair.State} {c d : D}

def ReadyToResume (z : Pair.State) :=
  ∀ c d, ((z c).scan d).exited = true ∨ Lift.Compatible ((z c).scan d)

def Fits (B : Launch) (p : List Choice) :=
  ∀ v : Pair.Trace B, Realizes v p → Exact v p.length

def Fresh (v : Pair.Trace B) (n : Nat) :=
  ∀ c, Lift.FreshAfter (v.channel c) n

theorem allFresh {n} (clear : ∀ i, n ≤ i → ∀ c l, ((v.offer i).atChannel c).sample l = none) :
    Fresh v n := by
  intro c i le
  funext word lane
  exact World.latestLane _ _ _ _ _ (clear i le c lane)

theorem regular (B : Launch) (p : List Choice) : Fresh (extend B p) p.length := by
  apply allFresh
  intro i le c l
  have eq : (extend B p).offer i = Pair.choose B i := past _ _ le
  rw [eq]
  unfold Choice.atChannel
  split <;> rfl

theorem serialized {k} (h : Serial B p z c d v k) : Fresh v p.length := by
  apply allFresh
  intro i le e l
  by_cases lt : i < k
  · rw [h.first i le lt]
    unfold Choice.atChannel
    split <;> rfl
  · rw [h.second i (Nat.le_of_not_gt lt)]
    unfold Choice.atChannel
    split <;> rfl

theorem resumeSide {a : Input} {u : Run a} {n}
    (cold : u.state 0 = World.initial a) (old : Lift.Reads u d n)
    (stage : (board u d n).exited = true ∨ Lift.Compatible (board u d n))
    (currentAfter : Lift.FreshAfter u n) : ∀ i, Lift.ReadAt u d i := by
  rcases stage with done|good
  · intro i
    by_cases lt : i < n
    · exact old i lt
    have le := Nat.le_of_not_gt lt
    constructor
    · intro s w _
      refine ⟨i,Nat.le_refl i,?_⟩
      rw [currentAfter i le]; rfl
    · intro s r _
      refine ⟨i,Nat.le_refl i,?_⟩
      rw [raw,currentAfter i le]
      exact (Nat.min_self _).symm
    · intro _ live
      exact (Bool.false_ne_true (live.symm.trans ((u.grows le).exited d done))).elim
  · exact Lift.resume cold old good currentAfter

theorem fitIff (h : Realizes v p) : Fits B p ↔ Reads v p.length :=
  ⟨fun ok => (exactIff h.init _).mp (ok v h),
    fun ok _ real => (exactIff real.init _).mpr (inherits h real ok)⟩

theorem resume (ok : Fits B p) (ready : ReadyToResume z)
    (ext : Continuation B p z w) (fresh : Fresh w p.length) : Admissible w := by
  have cold := ext.properties.cold
  have old := (fitIff (v := w) ⟨cold,ext.same⟩).mp ok
  rw [← ext.anchor] at ready
  exact fun c d => resumeSide (coldChannel w cold c) (old c d) (ready c d) (fresh c)

theorem enabled (ran : Global B p z) (ok : Fits B p) (ready : ReadyToResume z) :
    Admissible (extend B p) :=
  resume ok ready (continuation ran) (regular B p)

theorem either (ran : Global B p z) (ok : Fits B p) (ready : ReadyToResume z) (diff : c ≠ d) :
    ∃ w k, Serial B p z c d w k ∧ ∃ l : Lines w, Eventually (Completed w l) ∧
      ∃ m, Potential.Costed B p z w m := by
  obtain ⟨w,k,h⟩ := serial ran diff
  have e := h.extension
  let l := paths e.properties.cold (resume ok ready e (serialized h))
  exact ⟨w,k,h,l,(l.witness e.properties.cold e.fair).2.1,Potential.costed e⟩

#assert_proof_axioms allFresh
#assert_proof_axioms regular
#assert_proof_axioms serialized
#assert_proof_axioms resumeSide
#assert_proof_axioms fitIff
#assert_proof_axioms resume
#assert_proof_axioms enabled
#assert_proof_axioms either
end Q1.Progress.Native.Joint.Mapping
