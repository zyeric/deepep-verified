import LWComplete

/-! Eliminate the need to supply a well-formed trajectory. Every stream
of channel selections, sites and raw lane samples drives exactly one
cold trajectory. Tests here consume only its original finite prefixes. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
variable {B : Launch} {v w : Pair.Trace B}

def play (B : Launch) (f : Nat → Choice) : Pair.Trace B where
  state i c := drive (B.slice c) (Pair.initial B c) (fun j => (f j).atChannel c) i
  offer := f
  origin := .initial
  step _ := rfl

theorem deterministic (cold : v.state 0 = Pair.initial B) (init : w.state 0 = Pair.initial B)
    (offers : v.offer = w.offer) : v = w := by
  have states : v.state = w.state := by
    funext i
    have a := v.replay i
    have b := w.replay i
    rw [offers,cold] at a
    rw [init] at b
    exact Option.some.inj (a.symm.trans b)
  cases v
  cases w
  simp only at states offers
  cases states
  cases offers
  rfl

theorem uniqueStream (f : Nat → Choice) :
    v = play B f ↔ v.state 0 = Pair.initial B ∧ v.offer = f := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · exact fun p => deterministic p.1 rfl p.2

def Accepted (B : Launch) (f : Nat → Choice) :=
  ∀ i, (Q1.Progress.Evening.Monitor.AllWords.run B (Native.tape f i)).strict = none

theorem accepted_iff (cold : v.state 0 = Pair.initial B) :
    Accepted B v.offer ↔ ReadsLegal v := by
  rw [prefixes_iff cold]
  exact forall_congr' (fun i => Q1.Progress.Evening.Monitor.AllWords.provider_iff cold i)

theorem alarm {i n : Nat} (f : Nat → Choice) :
    (Q1.Progress.Evening.Monitor.AllWords.run B (Native.tape f n)).strict = some i ↔
      i < n ∧ Q1.Progress.Evening.Provider (play B f) i ∧ Fault (play B f) i :=
  alarm_iff (v := play B f) rfl n i

#assert_proof_axioms deterministic
#assert_proof_axioms uniqueStream
#assert_proof_axioms accepted_iff
#assert_proof_axioms alarm
#print axioms accepted_iff
end Q1.Progress.Output.Dispatch.Late
