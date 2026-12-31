import DClock
import O1InverseTables

/-! A simultaneous positive instance. All eight (channel,domain,source)
columns have an actual copy on reader 7 past *both* wrap thresholds.
The schedule uses the shared RC launch, with idle offers left in place. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CreditBridge.Lift
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

abbrev B := RCJoint.launch
abbrev v := RCExportJoint.actual
def token (c : D) := c.val * 5 + 4
def row (c : D) (s : S) := s.val * 10 + token c

theorem lookup (c d : D) (s : S) :
    wants B d 7 s (token c) ∧
    Inverse.locate B d 7 s (token c) = some ⟨c,4,4,4⟩ ∧
    Inverse.query B d 7 s (token c) = some (row c s) := by
  unfold wants
  rcases two c with rfl | rfl <;> rcases two d with rfl | rfl <;>
    rcases two s with rfl | rfl <;> decide +kernel

theorem schedule : All.UsesTurns v := All.schedule B
theorem precise : Endpoints v := turns rfl schedule
theorem fair : v.Fair := Native.Joint.Execute.fair B
theorem history : ∀ k, Viability.PairTest .history v (fun _ _ => true) k :=
  (allCuts_iff rfl fair).mpr precise

theorem indexBound {l : Launch} {w : Pair.Trace l} {d r n e}
    (a : Actual w d r n e) :
    (Inverse.indices l d r e).rank ≤ e.point.index := by
  have hi := sum (w.channel e.point.channel) d r e.clock
  rw [a.action.index] at hi
  have atCopy := (copyStep a.action.event).2.1
  change N9.CoordinatorWindow.hits _ e.source e.ticket ≤ _
  rw [← atCopy]
  rcases two e.source with h|h <;> rw [h] <;> omega

structure Column (n : Nat) (c d : D) (s : S) (e : Item) (x : Clocks) : Prop where
  actual : Actual v d 7 n e
  line : Line v d 7 n e x
  key : e.key B = (s,token c)
  channel : e.point.channel = c
  localToken : e.token = 4
  ticket : e.ticket = 4
  merged : 4 ≤ e.point.index
  position : e.row B d 7 = row c s
  byRow : Inverse.atRow (fun k => observe v k d 7 n) B d 7 (row c s) = some e
  byKey : Inverse.pull (fun k => observe v k d 7 n) B d 7 s (token c) = some e
  once : ∀ f, Actual v d 7 n f → f.key B = (s,token c) → f = e
  bill : ∃ h, Bill v d n e x h ∧ ∀ g, Bill v d n e x g → g = h

theorem witness {n} (cut : Cut v n) (c d : D) (s : S) :
    ∃ e x, Column n c d s e x := by
  obtain ⟨yes,loc,query⟩ := lookup c d s
  obtain ⟨e,a,key,once⟩ := ((cut.rows d 7).delivery s (token c)).mp yes
  obtain ⟨x,line⟩ := Output.line cut.cold a
  have ids := Inverse.actual a
  rw [key] at ids
  have eq : Inverse.indices B d 7 e = ⟨c,4,4,4⟩ := Option.some.inj (ids.symm.trans loc)
  have atRow : Inverse.query RCJoint.launch d 7 (e.key RCJoint.launch).1
      (e.key RCJoint.launch).2 = some (e.row RCJoint.launch d 7) := Inverse.query_iff.mpr a.source
  rw [key] at atRow
  have position : e.row B d 7 = row c s := Option.some.inj (atRow.symm.trans query)
  have ticket : e.ticket = 4 := congrArg Inverse.Indices.rdma eq
  have bound := indexBound a
  rw [eq] at bound
  exact ⟨e,x,a,line,key,congrArg Inverse.Indices.channel eq,congrArg Inverse.Indices.token eq,
    ticket,bound,position,(Inverse.atRow_iff cut.cold (fun _ => rfl)).mpr ⟨a,position⟩,
    (Inverse.pull_iff cut.cold (fun _ => rfl)).mpr ⟨a,key⟩,once,
    paidAt cut line (Nat.le_of_eq ticket.symm)⟩

theorem all : ∃ n, Cut v n ∧ Fixed v n ∧
    ∃ tr : Streams v, (∀ c d, let y := (tr c d).point n
      Completed (v.channel c) c d n y.atCut y.frames) ∧
      ∀ c d s, ∃ e x, Column n c d s e x := by
  obtain ⟨n,cut,fixed⟩ := common rfl fair
  obtain ⟨tr⟩ := (streams_iff rfl fair).mpr precise
  exact ⟨n,cut,fixed,tr,clocked cut tr,witness cut⟩

#assert_proof_axioms lookup
#assert_proof_axioms precise
#assert_proof_axioms history
#assert_proof_axioms indexBound
#assert_proof_axioms witness
#assert_proof_axioms all
#print axioms all
end Q1.Progress.Output.Dispatch.Wrap
