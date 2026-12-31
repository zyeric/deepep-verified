import BPair
import BNativePort

/-! A theorem consumer over the same finite histories as Pair.tick.
The parametric statement requires a theorem per replay, with the very same
input, clock and world. The concrete Port instance has no such premise. -/
namespace Q1.Progress.Native
open ForwardCredit (Key)
variable {b : Launch} {p : List Choice} {z : Pair.State}

abbrev Claim := Launch → List Choice → Pair.State → Prop

def At (P : Claim) (v : Pair.Trace b) (i : Nat) := P b (tape v.offer i) (v.state i)

def PerChannel (C : Launch → D → List Attempt → World → Prop) : Claim :=
  fun a h x => ∀ c, C a c (h.map (fun k => k.atChannel c)) (x c)

theorem liftChannels {C : Launch → D → List Attempt → World → Prop}
    (provide : ∀ (c : D) {h x}, Prefix (b.slice c) h x → C b c h x)
    (run : Global b p z) : PerChannel C b p z := fun c => provide c (channel run c)

theorem sameClock {C : Launch → D → List Attempt → World → Prop}
    (v : Pair.Trace b) {n : Nat} (ok : At (PerChannel C) v n) (c) :
    C b c (tape (v.channel c).offer n) ((v.channel c).state n) := by
  rw [← channel_tape]
  exact ok c

structure Solution (P : Claim) (v : Pair.Trace b) : Prop where
  cold : v.state 0 = Pair.initial b
  prefixes : ∀ n, Global b (tape v.offer n) (v.state n) ∧ At P v n
  advance : ∀ c n, ¬ Complete (b.slice c) ((v.channel c).cut n) →
    ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → (v.channel c).cut j = (v.channel c).cut n) ∧
      Effective v c i ∧ At P v i ∧ At P v (i+1)
  finish : Eventually (fun j => v.Finished j ∧ At P v j)

theorem onRun {P : Claim} (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (fair : v.Fair) (ok : ∀ n, At P v n) : Solution P v := by
  refine ⟨cold,fun n => ⟨allChannels v cold n,ok n⟩,?_,?_⟩
  · intro c n off
    obtain ⟨i,h,eq,step⟩ := active v fair c n off
    exact ⟨i,h,eq,step,ok _,ok _⟩
  · obtain ⟨j,after⟩ := sustained v cold fair
    exact ⟨j,fun n hn => ⟨after n hn,ok n⟩⟩

theorem compose {P : Claim} (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (fair : v.Fair) (proveAt : ∀ {h x}, Global b h x → P b h x) : Solution P v :=
  onRun v cold fair fun n => proveAt (allChannels v cold n)

def Ports : Claim := fun a _ x =>
  ∀ k : Key, (column (a.slice k.channel) (x k.channel) k).Safe 4

theorem portsAt (run : Global b p z) : Ports b p z :=
  fun k => safe (reached (channel run k.channel)) k

theorem control (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (fair : v.Fair) :
    Solution Ports v := compose v cold fair portsAt

/-- Identical choices and samples before n entail the identical entire
prefix of states. No assumption that earlier attempts were successful. -/
theorem agrees {v w : Pair.Trace b} (v0 : v.state 0 = Pair.initial b)
    (w0 : w.state 0 = Pair.initial b) {n : Nat} (t : tape v.offer n = tape w.offer n)
    (j : Nat) (le : j ≤ n) :
    tape v.offer j = tape w.offer j ∧ v.state j = w.state j := by
  have hj : tape v.offer j = tape w.offer j := by
    rw [← take_tape v.offer le,← take_tape w.offer le,t]
  have r := allChannels v v0 j
  rw [hj] at r
  exact ⟨hj,Option.some.inj (r.symm.trans (allChannels w w0 j))⟩

structure Extension (P : Claim) (b : Launch) (p : List Choice) (z : Pair.State)
    (v : Pair.Trace b) : Prop extends Solution P v where
  fair : v.Fair
  keep : tape v.offer p.length = p
  anchor : v.state p.length = z
  suffix : ∃ j q, p.length < j ∧ q ≠ [] ∧ tape v.offer j = p ++ q ∧
    CommVerify.replay (Pair.tick b) q z = some (v.state j) ∧ v.Finished j ∧ At P v j

theorem completeWith {P : Claim} (run : Global b p z)
    (proveAt : ∀ {h x}, Global b h x → P b h x) : Extension P b p z (extend b p) := by
  let v := extend b p
  obtain ⟨cold,keep,anchor⟩ := preserve run
  have fair := extendFair b p
  have cert := compose v cold fair proveAt
  refine ⟨cert,fair,keep,anchor,?_⟩
  obtain ⟨m,done⟩ := cert.finish
  let j := max m (p.length+1)
  let q := (tape v.offer j).drop p.length
  have gt : p.length < j := Nat.le_max_right _ _
  have h : tape v.offer j = p ++ q := by
    have eq : (tape v.offer j).take p.length = p := (take_tape _ (Nat.le_of_lt gt)).trans keep
    exact (List.take_append_drop p.length (tape v.offer j)).symm.trans
      (congrArg (fun h => h ++ q) eq)
  have ne : q ≠ [] := by
    intro empty
    rw [empty,List.append_nil] at h
    have eq := congrArg List.length h
    rw [tape_length] at eq
    omega
  have actual := (cert.prefixes j).1
  rw [h] at actual
  unfold Global at actual
  rw [concat run] at actual
  exact ⟨j,q,gt,ne,h,actual,done j (Nat.le_max_left _ _)⟩

theorem completion (run : Global b p z) : Extension Ports b p z (extend b p) :=
  completeWith run portsAt

#assert_proof_axioms liftChannels
#assert_proof_axioms sameClock
#assert_proof_axioms onRun
#assert_proof_axioms compose
#assert_proof_axioms portsAt
#assert_proof_axioms control
#assert_proof_axioms agrees
#assert_proof_axioms completeWith
#assert_proof_axioms completion
end Q1.Progress.Native
