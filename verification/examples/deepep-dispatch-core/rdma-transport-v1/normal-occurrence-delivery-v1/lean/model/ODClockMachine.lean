import ODRetireTime
import ODProbeClockBase
import ODOfferStream

/-! Online generation from site choices and lane cutoff proposals.
Only the native state and one retirement time per word are carried
between iterations. The controller has no access to the new sample. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
open CommVerify.EventGraph (Execution)
open RetireTime (Tags ledger mark)
open Viability (blank)
set_option maxRecDepth 65536
set_option maxHeartbeats 4300000

structure Program where
  route : Nat → D × Site
  clock : ProbeClock.Plan

def row (b : Scanner) : Option R :=
  if b.exited then none else if h : b.cursor < 8 then
    match b.flags with
    | none => some ⟨b.cursor,h⟩
    | some _ => none
  else none

def cut (b : Scanner) (r : R) (i : Nat) (q : L → Nat) (l : L) : Nat :=
  if r = 7 then ProbeClock.select (blank b) i q l else min i (q l)

theorem bounded (b : Scanner) (r : R) (i : Nat) (q : L → Nat) (l : L) :
    cut b r i q l ≤ i := by
  unfold cut
  split
  · exact ProbeClock.past _ _ _ _
  exact Nat.min_le_left _ _

def older (b : Scanner) (k : R → Nat) (i : Nat) (q : L → Nat) (l : L) : Bool :=
  match row b with
  | none => false
  | some r => decide (0 < k r ∧ cut b r i q l < k r)

def stale (slot : D × Site) (q : D → D → L → Nat)
    (x : Pair.State) (k : Tags) (i : Nat) (l : L) : Bool :=
  match slot.2 with
  | .scan d => older ((x slot.1).scan d) (k slot.1 d) i (q slot.1 d) l
  | _ => false

def issue (a : Program) (i : Nat) (x : Pair.State) (k : Tags) : Choice :=
  Online.propose (fun _ => a.route i)
    (fun _ => stale (a.route i) (fun c d => a.clock c d i) x k i) i

def advance (B : Launch) (a : Program) (i : Nat) (s : Pair.State × Tags) :
    Pair.State × Tags :=
  let y := (Pair.tick B (issue a i s.1 s.2) s.1).getD s.1
  (y,mark s.2 i y)

def prior (B : Launch) (a : Program) : Nat → Pair.State × Tags
  | 0 => (Pair.initial B,RetireTime.empty)
  | i+1 => advance B a i (prior B a i)

def generate (B : Launch) (a : Program) : Pair.Trace B where
  state i := (prior B a i).1
  offer i := issue a i (prior B a i).1 (prior B a i).2
  origin := .initial
  step _ := rfl

variable {B : Launch} {v : Pair.Trace B} {a b : Program} {i n : Nat}

theorem cold (B : Launch) (a : Program) : (generate B a).state 0 = Pair.initial B := rfl

theorem routing (B : Launch) (a : Program) (i : Nat) :
    ((generate B a).offer i).channel = (a.route i).1 ∧
    ((generate B a).offer i).offer.site = (a.route i).2 := ⟨rfl,rfl⟩

def Common (a b : Program) (n : Nat) : Prop :=
  ∀ i, i < n → a.route i = b.route i ∧ ∀ c d, a.clock c d i = b.clock c d i

theorem sameIssue (h : a.route i = b.route i ∧ ∀ c d, a.clock c d i = b.clock c d i)
    (x : Pair.State) (k : Tags) : issue a i x k = issue b i x k := by
  have q : (fun c d => a.clock c d i) = (fun c d => b.clock c d i) :=
    funext fun c => funext fun d => h.2 c d
  unfold issue
  rw [h.1,q]

theorem samePrior (B : Launch) (h : Common a b n) : prior B a n = prior B b n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have before := ih (fun t lt => h t (Nat.lt_succ_of_lt lt))
    simp only [prior,before,advance,sameIssue (h i (Nat.lt_succ_self _))]

theorem causal (B : Launch) (h : Common a b n) :
    (generate B a).state n = (generate B b).state n ∧
    ∀ i, i < n → (generate B a).offer i = (generate B b).offer i := by
  refine ⟨congrArg Prod.fst (samePrior B h),?_⟩
  intro i lt
  have before : prior B a i = prior B b i :=
    samePrior B (fun t small => h t (Nat.lt_trans small lt))
  change issue a i (prior B a i).1 (prior B a i).2 = issue b i (prior B b i).1 (prior B b i).2
  rw [before]
  exact sameIssue (h i lt) _ _

/-- Read the controller from the given trajectory's own pre-state.
No offers at i or later occur on the right hand side. -/
def Follows (v : Pair.Trace B) (a : Program) (n : Nat) : Prop :=
  ∀ i, i < n → v.offer i = issue a i (v.state i) (ledger v i)

private theorem together (init : v.state 0 = Pair.initial B)
    (step : ∀ i, i < n → v.offer i = issue a i (v.state i) (ledger v i) ∨
      v.offer i = (generate B a).offer i) :
    prior B a n = (v.state n,ledger v n) := by
  induction n with
  | zero => rw [init]; rfl
  | succ i ih =>
    have prev := ih (fun j h => step j (Nat.lt_succ_of_lt h))
    have offer : v.offer i = issue a i (v.state i) (ledger v i) := by
      rcases step i (Nat.lt_succ_self _) with here | there
      · exact here
      change v.offer i = issue a i (prior B a i).1 (prior B a i).2 at there
      rw [prev] at there
      exact there
    simp only [prior,prev,advance,← offer,v.step,Option.getD_some,ledger]

theorem follows_iff (init : v.state 0 = Pair.initial B) :
    Follows v a n ↔ ∀ i, i < n → v.offer i = (generate B a).offer i := by
  constructor
  · intro h i lt
    have same : prior B a i = (v.state i,ledger v i) :=
      together init (fun j small => .inl (h j (Nat.lt_trans small lt)))
    change v.offer i = issue a i (prior B a i).1 (prior B a i).2
    rw [same]
    exact h i lt
  intro h i lt
  have same : prior B a i = (v.state i,ledger v i) :=
    together init (fun j small => .inr (h j (Nat.lt_trans small lt)))
  rw [h i lt]
  change issue a i (prior B a i).1 (prior B a i).2 = _
  rw [same]

theorem byConstruction (B : Launch) (a : Program) (n : Nat) :
    Follows (generate B a) a n :=
  (follows_iff (cold B a)).mpr fun _ _ => rfl

theorem tags (B : Launch) (a : Program) (i : Nat) :
    (prior B a i).2 = ledger (generate B a) i :=
  congrArg Prod.snd (together (a := a) (n := i) (cold B a) (fun _ _ => .inr rfl))

theorem backed (init : v.state 0 = Pair.initial B) (follows : Follows v a n) :
    Q1.Progress.Evening.Backed v n := by
  intro c i lt w l ask
  apply Online.basicOrigin (u := v.channel c) (congrFun init c) _ ask
  change Online.basic ((v.offer i).atChannel c)
  rw [follows i lt]
  exact Online.basicProject (k := issue a i (v.state i) (ledger v i))
    (Online.proposalBasic (fun _ => a.route i)
      (fun _ => stale (a.route i) (fun c d => a.clock c d i) (v.state i) (ledger v i) i) i) c

theorem stream (B : Launch) (a : Program) :
    Poll.Stream (generate B a) (Poll.book (generate B a)) :=
  Poll.bookStream fun n => backed (cold B a) (byConstruction B a n)

#assert_proof_axioms bounded
#assert_proof_axioms cold
#assert_proof_axioms routing
#assert_proof_axioms sameIssue
#assert_proof_axioms samePrior
#assert_proof_axioms causal
#assert_proof_axioms follows_iff
#assert_proof_axioms byConstruction
#assert_proof_axioms tags
#assert_proof_axioms backed
#assert_proof_axioms stream
#print axioms causal
#print axioms follows_iff
#print axioms stream
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
