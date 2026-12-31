import BCombined
import SameHistory

/-! Consume the sealed SameHistory package, at the original pair clock.
This module uses no proposed ForwardCredit.Pipeline simulation. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {b : Launch} {p : List Choice} {z : Pair.State}
variable {v : Pair.Trace b} {c : D} {h : List Attempt} {x y : World} {o : Attempt}

def tag (c d : D) (s : S) : ForwardCredit.Key := ⟨0,0,d,c,s,0⟩

theorem sameInput (a : Input) (c d : D) (s : S) :
    (Native.spec a (tag c d s)).column s = CreditBridge.spec a c d s := rfl

theorem samePort (a : Input) (x : World) (c d : D) (s : S) :
    Native.column a x (tag c d s) = CreditBridge.column a x c d s := rfl

theorem samePack (u : Run a) (s : S) (t i : Nat) :
    Packed (u.state i) (u.state (i+1)) s t ↔ CreditBridge.Pack u s t i := Iff.rfl

theorem sameMark (u : Run a) (d : D) (s : S) (j i : Nat) :
    Installed (u.state i) (u.state (i+1)) d s j ↔ CreditBridge.Mark u d s i j := Iff.rfl

/-- A complete earlier native history at the very same time as the B obligations. -/
structure Together (b : Launch) (c : D) (u : Run (b.slice c)) (n : Nat) : Prop where
  native : Local b c u n
  author : CreditBridge.HistorySafe u n
  layout : ∀ d, ForwardCredit.Pipeline.Valid (CreditBridge.link (b.slice c) c d) ((b.slice c).policy d)

theorem together (u : Run (b.slice c)) (cold : u.state 0 = World.initial (b.slice c)) (n) :
    Together b c u n :=
  ⟨localAt u cold n,CreditBridge.safe u cold n,CreditBridge.layout (b.slice c) c⟩

def Finite (b : Launch) (c : D) (h : List Attempt) (x : World) :=
  Archive b c h x ∧ CreditBridge.AtCut (b.slice c) x ∧
    ∀ u : Run (b.slice c), u.state 0 = World.initial (b.slice c) →
      tape u.offer h.length = h → u.state h.length = x → Together b c u h.length

theorem consume (ran : Prefix (b.slice c) h x) : Finite b c h x :=
  ⟨archive ran,CreditBridge.reachSafe (reached ran),fun u cold _ _ => together u cold _⟩

theorem materialize (ok : Finite b c h x) :
    ∃ u : Run (b.slice c), u.state 0 = World.initial (b.slice c) ∧
      tape u.offer h.length = h ∧ u.state h.length = x ∧ Together b c u h.length := by
  obtain ⟨cold,keep,atX⟩ := retained ok.1.1
  exact ⟨_,cold,keep,atX,ok.2.2 _ cold keep atX⟩

def Combined : Claim := PerChannel Finite

theorem prefixes (run : Global b p z) : Combined b p z :=
  liftChannels (C := Finite) (fun _ => consume) run

theorem all (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (n : Nat) :
    At Combined v n ∧ ∀ c, Together b c (v.channel c) n :=
  ⟨prefixes (allChannels v cold n),
    fun c => ⟨localAt _ (coldChannel v cold c) _, CreditBridge.traceSafe v cold n c,
      CreditBridge.layout (b.slice c) c⟩⟩

theorem onClock (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) {n}
    (ok : At Combined v n) (c) : Together b c (v.channel c) n := by
  have h := (sameClock (C := Finite) v ok c).2.2
  rw [tape_length] at h
  exact h (v.channel c) (coldChannel v cold c) rfl rfl

theorem stepAt (hx : World.Reach a x) (edge : World.tick a o x = some y) :
    Frame a x o y ∧ CreditBridge.AtCut a x ∧ CreditBridge.AtCut a y :=
  ⟨frame hx edge,CreditBridge.reachSafe hx,(CreditBridge.stepSafe hx edge).2⟩

theorem solution (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (fair : v.Fair) :
    Solution Combined v := compose v cold fair prefixes

theorem extension (run : Global b p z) : Extension Combined b p z (extend b p) :=
  completeWith run prefixes

theorem fromReach (hx : Pair.Reach b z) :
    ∃ p, Global b p z ∧ Extension Combined b p z (extend b p) := by
  obtain ⟨p,ran⟩ := globalReach.mp hx
  exact ⟨p,ran,extension ran⟩

theorem resume (w : Pair.Trace b) (cold : w.state 0 = Pair.initial b) (n) :
    ∃ v, Extension Combined b (tape w.offer n) (w.state n) v ∧
      ∀ j, j ≤ n → tape v.offer j = tape w.offer j ∧ v.state j = w.state j := by
  have out := extension (allChannels w cold n)
  have eq := out.keep
  rw [tape_length] at eq
  exact ⟨_,out,agrees out.cold cold eq⟩

#assert_proof_axioms sameInput
#assert_proof_axioms samePort
#assert_proof_axioms samePack
#assert_proof_axioms sameMark
#assert_proof_axioms together
#assert_proof_axioms consume
#assert_proof_axioms materialize
#assert_proof_axioms prefixes
#assert_proof_axioms all
#assert_proof_axioms onClock
#assert_proof_axioms stepAt
#assert_proof_axioms solution
#assert_proof_axioms extension
#assert_proof_axioms fromReach
#assert_proof_axioms resume
end Q1.Progress.Native.Joint
