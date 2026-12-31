import NWOpen

/-! Pointwise progress on the given two-channel execution. A cut
demands a certificate for just one of its eligible work items.
The certificate constrains attempts and samples, never the next
state. The change it forces need not perform the named work. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
set_option maxRecDepth 65536
set_option maxHeartbeats 9200000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {c : D} {k : Work}

def Pressure (a : Input) (q : Q1.Progress.Cut) : Work → Prop
  | .issue d s => (q.link d s).issued + 4 < a.total d s
  | _ => True

def Enabled (v : Pair.Trace B) (n : Nat) (c : D) (k : Work) :=
  Ready (B.slice c) ((v.channel c).cut n) k ∧
    Pressure (B.slice c) ((v.channel c).cut n) k

/-- The credit-window obstruction supplies an eligible scan when
direct work is silent. This uses validity at n, not a fair suffix. -/
theorem enabledOfUnfinished (off : Unfinished v n c) : ∃ k, Enabled v n c k := by
  by_cases available : ∃ k, Extra.Window.Direct k ∧ Ready (B.slice c) ((v.channel c).cut n) k
  · obtain ⟨k,direct,ready⟩ := available
    refine ⟨k,ready,?_⟩
    cases k with
    | issue d _ =>
      have bad := direct d
      simp [Work.uses] at bad
    | _ => trivial
  have silent : Extra.Window.Silent (B.slice c) ((v.channel c).cut n) :=
    fun k direct ready => available ⟨k,direct,ready⟩
  rcases Extra.Window.failure ((v.channel c).valid n) silent off with
    ⟨s,d,jam⟩ | ⟨_,d,exit⟩
  · exact ⟨.issue d s,jam.active,jam.gap⟩
  exact ⟨.exit d,exit,True.intro⟩

/-- A scanner credit obligation only constrains repeated qualifying
requests while issued + 4 < total. Delivery and apply have no loads. -/
def Demand {a : Input} (u : Q1.Progress.Run a) : Work → Prop
  | .issue d s => ∀ r, Extra.Window.Column u d r s
  | k => Extra.Local.Load u k

def Supported (v : Pair.Trace B) (c : D) (k : Work) :=
  (v.channel c).Schedules k ∧ Demand (v.channel c) k

def OneReady (v : Pair.Trace B) :=
  ∀ n, (∃ c k, Enabled v n c k) → ∃ c k, Enabled v n c k ∧ Supported v c k

theorem demandOfFair {a : Input} {u : Q1.Progress.Run a} (fair : u.Fair) (k : Work) :
    Demand u k := by
  have read := (Extra.Local.latest fair.visible).needs k
  cases k with
  | issue d s => exact fun r => (Extra.Window.ofOriginal fair).column d r s
  | _ => exact read

theorem oneReadyOfFair (fair : v.Fair) : OneReady v := by
  rintro n ⟨c,k,ready⟩
  exact ⟨c,k,ready,(fair c).schedules k,demandOfFair (fair c) k⟩

/-- The scanner reduction needs the pressure guard only if the
selected effective cut never changes. The other cases use Local.off. -/
theorem demandOnPlateau {a : Input} {u : Q1.Progress.Run a}
    (flat : Extra.Plateau u n) (pressure : Pressure a (u.cut n) k) (load : Demand u k) :
    Extra.Local.Load u k := by
  cases k with
  | issue d s =>
    exact fun r => Extra.Window.needed (d := d) (s := s) (r := r) flat pressure (load r)
  | _ => exact load

theorem localChange (on : Enabled v n c k) (ok : Supported v c k) :
    ∃ j, n ≤ j ∧ (v.channel c).cut j ≠ (v.channel c).cut n := by
  apply Classical.byContradiction
  intro stuck
  have flat : Extra.Plateau (v.channel c) n :=
    ⟨fun j le => Classical.byContradiction (fun diff => stuck ⟨j,le,diff⟩)⟩
  exact Extra.Local.off flat k ok.1 (demandOnPlateau flat on.2 ok.2) on.1

/-- No global fairness or legality, including on the other channel.
The first change is effective on the selected channel. The raw
steps before it need not stutter on other projections. -/
theorem advance (cold : v.state 0 = Pair.initial B)
    (on : Enabled v n c k) (ok : Supported v c k) :
    ∃ i, FirstChange (v.channel c).cut n i ∧ Native.Joint.Advance v c i ∧
      ∀ j, FirstChange (v.channel c).cut n j → j = i := by
  obtain ⟨_,le,ne⟩ := localChange on ok
  obtain ⟨i,ge,_,still,diff⟩ := Native.boundary (f := (v.channel c).cut) le ne
  have first : FirstChange (v.channel c).cut n i := ⟨ge,still,diff⟩
  have picked : (v.offer i).channel = c := by
    apply Classical.byContradiction
    intro away
    exact diff (congrArg (fun x : World => x.cut (B.slice c)) (Pair.isolated (v.step i) c away))
  exact ⟨i,first,Native.Joint.advance cold ⟨picked,(v.channel c).mono i,diff,
    fun e h => Pair.isolated (v.step i) e (fun eq => h (eq.symm.trans picked))⟩,
    fun _ other => other.only first⟩

theorem oneAdvance (cold : v.state 0 = Pair.initial B) (ok : OneReady v)
    (pending : ¬ v.Finished n) :
    ∃ c k i, Enabled v n c k ∧ Supported v c k ∧
      FirstChange (v.channel c).cut n i ∧ Native.Joint.Advance v c i := by
  have demand : ∃ c k, Enabled v n c k := by
    apply Classical.byContradiction
    intro no
    apply pending
    apply (Timeout.finish_iff cold n).mp
    intro c
    exact Classical.byContradiction fun off => no ⟨c,enabledOfUnfinished (v := v) (c := c) (n := n) off⟩
  obtain ⟨c,k,on,h⟩ := ok n demand
  obtain ⟨i,first,step,_⟩ := advance cold on h
  exact ⟨c,k,i,on,h,first,step⟩

/-- Bounded monotone effective counters yield a common stable suffix
without any service input. One certified ready item across both
channels then suffices to rule out an unfinished cut on that suffix. -/
theorem oneReady_iff (cold : v.state 0 = Pair.initial B) :
    OneReady v ↔ ∃ m, v.Finished m := by
  constructor
  · intro ok
    obtain ⟨n,fixed⟩ := Fixed.fin (x := fun (i : Nat) (c : D) => (v.channel c).cut i)
      (fun c => (v.channel c).settles)
    refine ⟨n,?_⟩
    apply Classical.byContradiction
    intro pending
    obtain ⟨c,_,i,_,_,change,_⟩ := oneAdvance cold ok pending
    exact change.2.2 (congrFun (fixed (i+1) i (Nat.le_succ_of_le change.1) change.1) c)
  rintro ⟨_,done⟩
  exact oneReadyOfFair (terminalFair done.complete)

theorem raw_iff (cold : v.state 0 = Pair.initial B) :
    OneReady v ↔ RetryService v ∧ SettledSamples v := by
  rw [← rawFair_iff]
  refine ⟨?_,oneReadyOfFair⟩
  intro h
  obtain ⟨_,done⟩ := (oneReady_iff cold).mp h
  exact terminalFair done.complete

#assert_proof_axioms enabledOfUnfinished
#assert_proof_axioms demandOfFair
#assert_proof_axioms oneReadyOfFair
#assert_proof_axioms demandOnPlateau
#assert_proof_axioms localChange
#assert_proof_axioms advance
#assert_proof_axioms oneAdvance
#assert_proof_axioms oneReady_iff
#assert_proof_axioms raw_iff
#print axioms oneReady_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
