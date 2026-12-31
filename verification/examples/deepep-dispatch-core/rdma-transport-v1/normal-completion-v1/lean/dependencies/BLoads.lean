import BClient

/-! A strictly weaker read contract in isolation. Embed the actual
non-cold local example in a cold Pair trace. Transport is missing, so
there is no contradiction with the equivalence for the full service set. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {p : List Attempt}

def attach (p : List Attempt) (u : Run a) : Run a :=
  driveRun (x := World.initial a) .initial (retain p (fun n => u.offer (n-p.length)))

theorem recover (pastRun : Prefix a p (u.state 0)) : Offset (attach p u) u p.length := by
  let w := attach p u
  have eq : tape w.offer p.length = p := kept _ _
  have first : w.state p.length = u.state 0 := by
    have ran := every w rfl p.length
    rw [eq] at ran
    exact Option.some.inj (ran.symm.trans pastRun)
  have same (i) : w.offer (p.length+i) = u.offer i := by
    have saved := past p (fun n => u.offer (n-p.length)) (i := p.length+i) (by omega)
    exact saved.trans (congrArg u.offer (by omega))
  refine ⟨?_,same⟩
  intro i
  change w.state _ = _
  induction i with
  | zero => exact first
  | succ i ih =>
    have pair := w.step (p.length+i)
    rw [same,ih,u.step] at pair
    exact (Option.some.inj pair).symm

theorem Offset.sufficient {w : Run a} {n} (eq : Offset w u n) :
    Extra.Sufficient w ↔ Extra.Sufficient u := by
  apply eventualShift (t := n)
  intro i
  rw [eq.sites,eq.states,eq.loads,eq.cuts]

theorem Alternates.loadsOnly {w : Run a} {c} (eq : Alternates c w u)
    (weak : Extra.LoadOnly u) : Extra.LoadOnly w :=
  ⟨eq.ordinary weak.1,fun d r => (eq.vote d r).mpr (weak.2.1 d r),
    fun d r s => (eq.column d r s).mpr (weak.2.2 d r s)⟩

variable {B : Launch} {c : D}

theorem embedWeak {trace : Run (B.slice c)}
    (weak : Extra.Sufficient trace) (lag : ¬ trace.Visible) (dropped : ¬ trace.FairKind .transport) :
    ∃ (w : Pair.Trace B) (n : Nat) (cold : Run (B.slice c)),
      w.state 0 = Pair.initial B ∧ Cadence w ∧ Offset cold trace n ∧
      Alternates c (w.channel c) cold ∧
      (∀ j, AtTime w j) ∧ (∀ e, Extra.LoadOnly (w.channel e)) ∧
      ¬ (w.channel c).Visible ∧ ¬ (w.channel c).FairKind .transport ∧
      (∀ e, e ≠ c → (w.channel e).Fair) ∧ (∀ j, ¬ End w j) := by
  obtain ⟨p,prior⟩ := reach.mp trace.origin
  let x := attach p trace
  have offset : Offset x trace p.length := recover prior
  let runs := withPeer B c x
  let w := interleave runs
  have cold : Started runs := starts (B := B) (c := c) (u := x) rfl
  have self : Alternates c (w.channel c) x := by
    have eq := alternating cold c
    unfold runs at eq
    rwa [withSelf] at eq
  have other (d : D) (ne : d ≠ c) : (w.channel d).Fair := by
    apply (alternating cold d).fair.mpr
    unfold runs
    rw [withOther _ ne]
    exact singleFair _ _
  have off : ¬ (w.channel c).Visible := fun sees => lag (offset.visible.mp (self.visible.mp sees))
  refine ⟨w,_,x,rfl,fun _ => rfl,offset,self,safeAt _ rfl,?_,off,
    fun serves => dropped ((offset.service _).mp ((self.service _).mp serves)),other,?_⟩
  · intro d
    by_cases eq : d = c
    · subst d; exact self.loadsOnly (Extra.weakerLoad (offset.sufficient.mpr weak))
    · exact Extra.weakerLoad (Extra.weaker (other d eq).visible)
  · intro j done
    exact off (fairAfter (done.done.complete c)).visible

theorem readSeparation :
    ∃ w : Pair.Trace Cases.uneven, w.state 0 = Pair.initial Cases.uneven ∧ Cadence w ∧
      (∀ i, AtTime w i) ∧ (∀ c, Extra.LoadOnly (w.channel c)) ∧
      ¬ (w.channel 0).Visible ∧ ¬ (w.channel 0).FairKind .transport ∧ (w.channel 1).Fair ∧
      (∀ j, ¬ End w j) ∧
      ∃ n, ∀ i, n ≤ i →
        let z := w.channel 0
        let t := turn 0 i
        (z.state t).asks (Cases.uneven.slice 0) 0 (z.site t) = some (.ready 0 0) ∧
        z.values t (.ready 0 0) 0 = 0 ∧ (z.state t).ready 0 0 = 2 := by
  obtain ⟨weak,lag,no,actual⟩ := Extra.Submit.strict
  obtain ⟨w,n,cold,start,order,tail,self,safe,reads,missing,transport,peer,never⟩ :=
    embedWeak (B := Cases.uneven) (c := 0) (trace := Extra.Submit.stale) weak lag no
  refine ⟨w,start,order,safe,reads,missing,transport,peer 1 (by decide),never,n,?_⟩
  intro i ge
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
  dsimp only
  rw [self.states,self.sites,self.loads,tail.states,tail.sites,tail.loads]
  exact actual k

#assert_proof_axioms recover
#assert_proof_axioms Offset.sufficient
#assert_proof_axioms Alternates.loadsOnly
#assert_proof_axioms embedWeak
#assert_proof_axioms readSeparation
end Q1.Progress.Native.Joint
