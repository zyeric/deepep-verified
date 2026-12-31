import BErase

/-! Both channels still have original input tokens, but every packet
filter is empty. The entire credit observation can be final before the
sender has joined. Re-use an arbitrary successful execution for the prefix. -/
namespace Q1.Progress.Native.Joint.Empty

def launch : Launch := ⟨fun _ => 2,fun _ => 1,fun _ _ _ => 0,0⟩

theorem zeros (c : D) : NoneRouted (launch.slice c) := by
  intro d s
  decide +revert

theorem nonempty (c : D) (s : S) : (launch.slice c).count s = 1 := by decide +revert

theorem pending (x : World) (c : D) (s : S) :
    ((initialTx x).cut (launch.slice c)).joined s = false := by
  apply Bool.eq_false_iff.mpr
  intro impossible
  change ((initialTx x).tx s).joined (launch.slice c) s = true at impossible
  have all := of_decide_eq_true impossible
  have first := all 0 (List.mem_range.mpr (by rw [nonempty]; decide))
  exact Bool.false_ne_true first.1

theorem shared {a : Input} {x : World} (noRoutes : NoneRouted a) (hx : World.Reach a x) (d s) :
    observable ((initialTx x).cut a) d s = observable (x.cut a) d s := by
  have eq : (initialTx x).ready d s = x.ready d s := (zeroReady noRoutes hx d s).symm
  have same : ((initialTx x).cut a).link d s = (x.cut a).link d s := by
    simp only [World.cut,eq]
    rfl
  unfold observable
  rw [same]
  rfl

theorem openWork :
    ∃ p z, Global launch p z ∧ Combined launch p z ∧
    (∀ c d s, Settled ((launch.slice c).total d s) (observable ((z c).cut (launch.slice c)) d s)) ∧
    ∀ c s, ((z c).cut (launch.slice c)).joined s = false := by
  let w := extend launch []
  obtain ⟨j,fin⟩ := w.actualFinish rfl (extendFair _ _)
  have run := trace zeros (allChannels w rfl j)
  refine ⟨_,_,run,prefixes run,?_,fun c s => pending _ c s⟩
  intro c d s
  rw [shared (x := w.state j c) (zeros c) ((w.channel c).reached j) d s]
  exact full (fin.complete c) d s

theorem residualRun :
    ∃ v : Pair.Trace launch, v.state 0 = Pair.initial launch ∧ v.Fair ∧ Solution Combined v ∧
      ∃ n, ∀ c, AllSettled v c n ∧ ¬ Complete (launch.slice c) ((v.channel c).cut n) ∧
        (∀ j, n ≤ j → ∀ d s, CreditBridge.column (launch.slice c) (v.state j c) c d s =
          CreditBridge.column (launch.slice c) (v.state n c) c d s) ∧
        ∃ i, n ≤ i ∧ Effective v c i ∧ Chosen v c i ∧
          Internal ((v.channel c).cut i) ((v.channel c).cut (i+1)) := by
  obtain ⟨p,z,run,_,complete,openJobs⟩ := openWork
  have ext := extension run
  let v := extend launch p
  have state : v.state p.length = z := ext.anchor
  refine ⟨v,ext.cold,ext.fair,ext.toSolution,p.length,?_⟩
  intro c
  have settled : AllSettled v c p.length := by
    intro d s
    change Settled _ (observable ((v.state p.length c).cut (launch.slice c)) d s)
    rw [state]
    exact complete _ _ _
  have off : ¬ Complete (launch.slice c) ((v.channel c).cut p.length) := by
    change ¬ Complete _ ((v.state p.length c).cut (launch.slice c))
    rw [state]
    exact fun done => Bool.false_ne_true ((openJobs c 0).symm.trans (done.joined 0))
  exact ⟨settled,off,(residual ext.fair settled off).2⟩

#assert_proof_axioms zeros
#assert_proof_axioms nonempty
#assert_proof_axioms pending
#assert_proof_axioms shared
#assert_proof_axioms openWork
#assert_proof_axioms residualRun
end Q1.Progress.Native.Joint.Empty
