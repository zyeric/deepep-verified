import BUse
import BComposition

/-! History-sensitive safety with progress on the same Launch, clock and choices. -/
namespace Q1.Progress.Native
open ForwardCredit (Key)
variable {b : Launch} {p : List Choice} {z : Pair.State} {c : D}

/-- The fields mention only events at indices strictly below n, the
terminal cut n and earlier cuts. No proposed suffix is a hypothesis. -/
structure Local (b : Launch) (c : D) (u : Run (b.slice c)) (n : Nat) : Prop where
  port : ∀ k : Key, k.channel = c → (column (b.slice c) (u.state n) k).Safe 4
  history : ∀ d r, Run.History ((b.slice c).cfg d r) (u.owner d r n) (u.journal d r n)
  reports : ∀ d r s q, q < ((u.cut n).port d r).report s →
    ∃ h, h < n ∧ u.Stores d r s h (((u.cut n).port d r).report s) ∧ Covered u d r s h q
  access : ∀ d r s q, q < (point u d r s n).safe → Covered u d r s n q
  costs : ∀ (key : Key), key.channel = c → ∀ t i, i < n →
    Packed (u.state i) (u.state (i+1)) key.source t →
    t ∈ (b.slice c).tokens key.domain key.source → 4 ≤ (b.slice c).ticket key.domain key.source t →
    ∃ j g h v m, Reuse u key t i j g h v m

theorem localAt (u : Run (b.slice c)) (cold : u.state 0 = World.initial (b.slice c)) (n) :
    Local b c u n :=
  ⟨fun k _ => safe (u.reached n) k,fun d r => u.fromInitial cold d r n,
   fun _ _ _ _ lt => beforeReport cold lt,fun d r s => (cursor u cold d r s n).finished,
   fun key _ _ _ _ => reuse u cold key⟩

/-- Finite history as a nonempty set of actual realizations. There is
an explicit ordinary run, and *any* realization has the same obligations. -/
def Archive (b : Launch) (c : D) (h : List Attempt) (x : World) :=
  Prefix (b.slice c) h x ∧
    ∀ u : Run (b.slice c), u.state 0 = World.initial (b.slice c) →
      tape u.offer h.length = h → u.state h.length = x → Local b c u h.length

def Checked : Claim := PerChannel Archive

theorem archive {h : List Attempt} {x : World} (ran : Prefix (b.slice c) h x) :
    Archive b c h x := ⟨ran,fun u cold _ _ => localAt u cold _⟩

theorem realised {h : List Attempt} {x : World} (ok : Archive b c h x) :
    ∃ u : Run (b.slice c), u.state 0 = World.initial (b.slice c) ∧
      tape u.offer h.length = h ∧ u.state h.length = x ∧ Local b c u h.length := by
  obtain ⟨cold,keep,atX⟩ := retained ok.1
  exact ⟨_,cold,keep,atX,ok.2 _ cold keep atX⟩

theorem check (run : Global b p z) : Checked b p z :=
  liftChannels (C := Archive) (fun _ => archive) run

theorem useAt (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (n) (ok : At Checked v n) (c) : Local b c (v.channel c) n := by
  have h := (sameClock (C := Archive) v ok c).2
  rw [tape_length] at h
  exact h (v.channel c) (coldChannel v cold c) rfl rfl

theorem verified (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (fair : v.Fair) :
    Solution Checked v := compose v cold fair check

theorem safeExtension (run : Global b p z) : Extension Checked b p z (extend b p) :=
  completeWith run check

theorem safeFromReach (reach : Pair.Reach b z) :
    ∃ p : List Choice, Global b p z ∧ Extension Checked b p z (extend b p) := by
  obtain ⟨p,ran⟩ := globalReach.mp reach
  exact ⟨p,ran,safeExtension ran⟩

/-- Interpreting an arbitrary earlier point in a potentially unfair run.
The extension reproduces all earlier states and offers, including stale values. -/
theorem resume (w : Pair.Trace b) (cold : w.state 0 = Pair.initial b) (n) :
    ∃ v, Extension Checked b (tape w.offer n) (w.state n) v ∧
      ∀ j, j ≤ n → tape v.offer j = tape w.offer j ∧ v.state j = w.state j := by
  have out := safeExtension (allChannels w cold n)
  have eq := out.keep
  rw [tape_length] at eq
  exact ⟨_,out,agrees out.cold cold eq⟩

#assert_proof_axioms localAt
#assert_proof_axioms archive
#assert_proof_axioms realised
#assert_proof_axioms check
#assert_proof_axioms useAt
#assert_proof_axioms verified
#assert_proof_axioms safeExtension
#assert_proof_axioms safeFromReach
#assert_proof_axioms resume
end Q1.Progress.Native
