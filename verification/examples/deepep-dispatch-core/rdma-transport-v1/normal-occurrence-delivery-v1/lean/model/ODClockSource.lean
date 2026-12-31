import ODClockSample

/-! The chosen time is not itself a writer identifier. Resolve the
plateau to the initial write or to the unique strict retirement post. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
open CommVerify.EventGraph (Execution)
open RetireTime (ledger)
open Q1.Progress.Evening (AtRead Birth)
set_option maxRecDepth 65536
set_option maxHeartbeats 4100000

variable {B : Launch} {v : Pair.Trace B} {a : Program} {X : Execution Pulse.Node Nat}
    {i n t : Nat} {c d : D} {r : R} {l : L}

def source (k t : Nat) : Nat := if 0 < k ∧ k ≤ t then k else 0

theorem sourceAt (init : v.state 0 = Pair.initial B) (c d : D) (r : R) (le : t ≤ i) :
    let j := source (ledger v i c d r) t
    j ≤ t ∧ Poll.Written v (.put c (.retired d r) j) ∧
    (Word.retired d r).value ((v.channel c).cut j) =
      (Word.retired d r).value ((v.channel c).cut t) := by
  obtain ⟨bound,all⟩ := RetireTime.records init i c d r
  dsimp only [source]
  split
  · next seen =>
    refine ⟨seen.2,RetireTime.published init seen.1,?_⟩
    change ((v.state (ledger v i c d r) c).ports d r).retired.toNat =
      ((v.state t c).ports d r).retired.toNat
    rw [(all _ bound).mpr ⟨seen.1,Nat.le_refl _⟩,(all _ le).mpr seen]
  next off =>
    refine ⟨Nat.zero_le _,⟨Nat.le_refl _,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,?_⟩
    have no : ((v.state t c).ports d r).retired = false :=
      Bool.eq_false_iff.mpr fun yes => off ((all _ le).mp yes)
    change ((v.state 0 c).ports d r).retired.toNat = ((v.state t c).ports d r).retired.toNat
    rw [init,no]
    rfl

def writer (v : Pair.Trace B) (a : Program) (i : Nat) (c d : D) (r : R) (l : L) :=
  source (ledger v i c d r) (timeAt v a i c d r l)

theorem birth (init : v.state 0 = Pair.initial B) (follow : Follows v a n)
    (lt : i < n) (site : (v.channel c).site i = .scan d)
    (atRow : row ((v.state i c).scan d) = some r)
    (ask : AtRead (v.channel c) i (.retired d r) l) :
    Birth (v.channel c) i (.retired d r) l (writer v a i c d r l) := by
  have le := timeBound v a i c d r l
  obtain ⟨earlier,post,same⟩ := sourceAt init c d r le
  have eq := same.trans (effective init follow lt site atRow ask).symm
  exact ⟨Nat.le_trans earlier le,eq,fun k before => Nat.lt_of_lt_of_eq (post.2 k before) eq⟩

theorem readsFrom (init : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (follow : Follows v a n) (lt : i < n) (site : (v.channel c).site i = .scan d)
    (atRow : row ((v.state i c).scan d) = some r)
    (ask : AtRead (v.channel c) i (.retired d r) l) :
    let j := writer v a i c d r l
    X.readsFrom (.get c (.retired d r) i l) = .put c (.retired d r) j ∧
      X.cause (.put c (.retired d r) j) (.get c (.retired d r) i l) := by
  obtain ⟨j,src,rf,edge⟩ := log.version (c := c) ask
  have eq := src.unique (birth init follow lt site atRow ask)
  rw [eq] at rf edge
  exact ⟨rf,edge⟩

#assert_proof_axioms sourceAt
#assert_proof_axioms birth
#assert_proof_axioms readsFrom
#print axioms sourceAt
#print axioms readsFrom
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
