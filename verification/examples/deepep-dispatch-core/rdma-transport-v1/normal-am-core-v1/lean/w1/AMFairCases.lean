import AMRows
import AMGuard

/-! Four bad executions on a single nonempty launch. The first two
permit a fresh choice of a successful continuation at every cut,
yet retain only a partial output table on the actual tape. The
other two finish with all the right data, yet no successful
continuation can include their first faulty tick. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
open Independent (B fits starved stale split hole)
open Q1.Progress.Evening (Provider)
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting Event)
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

variable {v : Pair.Trace B} {i : Nat}

def Denied (v : Pair.Trace B) :=
  (¬ ∃ m, Success Independent.payload fits v m) ∧
    (∀ fuel m, Online.packed v fuel ≠ (m,.accepted))

theorem deny (cold : v.state 0 = Pair.initial B)
    (no : ¬ ∃ m, Success Independent.payload fits v m) : Denied v :=
  ⟨no,fun fuel m ok => no ⟨m,((Night.accepted Independent.payload fits cold fuel m).mp ok).2⟩⟩

structure Pending (v : Pair.Trace B) : Prop where
  good : ∀ i, Guard v i
  unsupported : ¬ OneReady v
  stuck : ∀ n, ¬ v.Finished n
  denied : Denied v
  budget : ∀ n, Online.packed v n = (n,.pending)
  repair : ∀ n, Checked v n ∧ Unfinished v n 1 ∧
    ∃ z m i, Move v z n 1 ∧ Checked z (n+1) ∧ Success Independent.payload fits z m ∧
      FirstChange (z.channel 1).cut n i ∧ i < m ∧ Native.Joint.Advance z 1 i
  jam : ∃ t, ∀ n, t ≤ n →
    (∃ k, Enabled v n 1 k) ∧ ∀ c k, Enabled v n c k → ¬ Supported v c k
  partialTable : Partial v

theorem pending (cold : v.state 0 = Pair.initial B) (legal : ReadsLegal v)
    (busy : ∀ n, Unfinished v n 1) (cells : Partial v) : Pending v := by
  have stuck (n) : ¬ v.Finished n := fun done => busy n (done.complete 1)
  have no : ¬ OneReady v := by
    intro ok
    obtain ⟨m,done⟩ := (oneReady_iff cold).mp ok
    exact stuck m done
  have noFair : ¬ v.Fair := fun fair => no (oneReadyOfFair fair)
  have guards := (guards_iff cold).mpr legal
  refine ⟨guards,no,stuck,deny cold (fun hit =>
    no ((success_iff Independent.payload fits cold).mpr hit).1),
    (PrefixData.allPending Independent.payload fits cold).mp
      ((PrefixData.gap Independent.payload fits cold).mpr ⟨legal,noFair⟩),?_,?_,cells⟩
  · intro n
    have earlier : Checked v n := fun i _ => guards i
    obtain ⟨z,m,i,move,prog,change,lt,step⟩ := (escape_iff cold n 1).mp ⟨earlier,busy n⟩
    exact ⟨earlier,busy n,z,m,i,move,
      (checked_iff (prog.readings (n+1)).cold _).mpr (prog.readings (n+1)),
      Night.build Independent.payload fits (prog.readings m) prog.first,change,lt,step⟩
  obtain ⟨t,fixed⟩ := Fixed.fin (x := fun (i : Nat) (c : D) => (v.channel c).cut i)
    (fun c => (v.channel c).settles)
  refine ⟨t,fun n le => ⟨enabledOfUnfinished (busy n),?_⟩⟩
  intro c k on h
  obtain ⟨j,ge,ne⟩ := localChange on h
  exact ne (congrFun (fixed j n (Nat.le_trans le ge) le) c)

theorem pendingBoth : Pending starved ∧ Pending stale :=
  ⟨pending rfl (Overlooked.always B) (Overlooked.busy B) bothPartial.1,
    pending Independent.blocked.start Independent.legalStale
      Independent.blocked.never bothPartial.2⟩

/-- A stronger diagnosis than absence of progress. On the stale
execution the only nonempty stream is blocked precisely on window
renewal. At least one recurring report obligation fails. -/
theorem staleJam :
    ∃ t, ∀ n, t ≤ n →
      Extra.Window.Blocked (B.slice 1) ((stale.channel 1).cut n) 0 0 ∧
      ∃ r, ¬ Extra.Window.Column (stale.channel 1) 0 r 0 := by
  let u := stale.channel 1
  obtain ⟨t,fixed⟩ := u.settles
  refine ⟨t,?_⟩
  intro n le
  have flat : Extra.Plateau u n := ⟨fun j ge => fixed j n (Nat.le_trans le ge) le⟩
  have sound := u.valid n
  have no : (u.cut n).joined 0 = false := by
    cases done : (u.cut n).joined 0 with
    | false => rfl
    | true =>
      have all := sound.packed 0 done 0
      have bound := Nat.le_trans (sound.links 0 0).reserved
        (Nat.add_le_add_right (sound.links 0 0).landed 4)
      have zero : ((u.cut n).link 0 0).issued = 0 := staleUnpaid n
      rw [all,zero] at bound
      exact False.elim (Nat.not_lt_of_ge bound Independent.large)
  have base := Independent.blocked.base 1
  obtain ⟨d,jam⟩ := Extra.Window.exhaust sound (base.silent flat) 0 no
  rcases two d with left | right
  · subst d
    refine ⟨jam,?_⟩
    apply Classical.byContradiction
    intro none
    have loads : Demand u (.issue 0 0) :=
      fun r => Classical.byContradiction (fun fail => none ⟨r,fail⟩)
    exact Extra.Local.off flat _ (base.schedules (.issue 0 0))
      (demandOnPlateau (k := .issue 0 0) flat jam.gap loads) jam.active
  subst d
  have empty : (B.slice 1).total 1 0 = 0 := by decide +kernel
  have gap := jam.gap
  rw [empty] at gap
  exact False.elim (Nat.not_lt_zero _ gap)

def CompleteTable (v : Pair.Trace B) (m : Nat) :=
  ∀ p : Posting v, (∃ X : Execution (Event p) Nat, Observed X) ∧
    ∀ X : Execution (Event p) Nat, Observed X → ∀ k, m ≤ k →
      Cell X k = specification Independent.payload ∧
      (∃ j, Cell X k 0 1 0 1 j (.x 7) 16) ∧ (∃ j, Cell X k 0 1 0 6 j (.x 7) 26)

theorem complete (cold : v.state 0 = Pair.initial B) {m : Nat} (done : v.Finished m) :
    CompleteTable v m := by
  intro p
  refine ⟨witnessRows cold p,?_⟩
  intro X good k le
  have all := (good k).2.2.2 (Native.persists v cold done le)
  exact ⟨all.1,
    (all.2 0 1 0 1 (.x 7) 16).mpr
      ⟨Independent.table.hits.1,(DLayout.seedWord B 0 1 0 1 7).trans (by decide +kernel)⟩,
    (all.2 0 1 0 6 (.x 7) 26).mpr
      ⟨Independent.table.hits.2,(DLayout.seedWord B 0 1 0 6 7).trans (by decide +kernel)⟩⟩

structure Rejected (v : Pair.Trace B) (i : Nat) : Prop where
  supported : OneReady v
  before : Checked v i
  loss : ¬ Guard v i
  denied : Denied v
  earlier : ∀ fuel, fuel ≤ i → Online.packed v fuel = (fuel,.pending)
  later : ∀ fuel, i < fuel → Online.packed v fuel = (i+1,.rejected i)
  blocked : ∀ z, Viability.PairedSame v z (i+1) →
    ¬ ∃ m, Success Independent.payload fits z m
  terminal : ∃ m, First v m ∧ i < m ∧ CompleteTable v m

theorem rejection (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (earlier : Provider v i) (bad : Fault v i) : Rejected v i := by
  have before := (checked_iff cold i).mpr earlier
  have loss : ¬ Guard v i := fun ok => (guard_iff cold i).mp ok bad
  have none : ¬ ∃ m, Success Independent.payload fits v m :=
    fun hit => loss (((success_iff Independent.payload fits cold).mpr hit).2 i)
  have still (n) (le : n ≤ i) : Provider v n ∧ ¬ v.Finished n := by
    have ok := (checked_iff cold n).mp (fun j lt => before j (Nat.lt_of_lt_of_le lt le))
    exact ⟨ok,fun done => ((terminal_iff cold).mpr ⟨n,done,ok⟩).2 i bad⟩
  have audit := PrefixData.report Independent.payload fits cold
  refine ⟨oneReadyOfFair fair,before,loss,deny cold none,?_,?_,?_,?_⟩
  · intro fuel le
    obtain ⟨ok,unfinished⟩ := still fuel le
    have wait := (audit.waiting fuel).mpr ⟨(audit.extend fuel).mpr ok,unfinished⟩
    exact Prod.ext ((audit.stops fuel).pending.mp wait).1 wait
  · intro fuel late
    have refuse := (audit.problem fuel i).mpr ⟨late,(audit.extend i).mpr earlier,fun p =>
      (prefixLegal_iff cold (i+1)).mpr ((audit.extend (i+1)).mp p) i (Nat.lt_succ_self _) bad⟩
    exact Prod.ext (((audit.stops fuel).failure i).mp refuse).1 refuse
  · rintro z same ⟨m,p,first,_⟩
    exact noRetained cold bad same ⟨m,first.1,p⟩
  obtain ⟨m,first⟩ := Independent.terminates cold fair
  exact ⟨m,first,Nat.lt_of_not_ge (fun le => (still m le).2 first.1),complete cold first.1⟩

theorem beforeHole : Provider hole 18 := by
  apply (prefixLegal_iff (v := hole) rfl 18).mp
  rintro i lt (⟨c,w,l,x,j,g⟩ | ⟨c,d,vote⟩)
  · obtain ⟨_,_,sample⟩ := Independent.requested (f := CreditBridge.Lift.Gap.choose 1) (n := 19) g.1
    have ne := Nat.ne_of_lt lt
    simp [CreditBridge.Lift.Gap.choose,ne,fresh] at sample
  exact Independent.aligned i c d vote

theorem rejectedBoth : Rejected hole 18 ∧ Rejected split 22 :=
  ⟨rejection rfl (Native.extendFair _ _) beforeHole (.inl ⟨_,_,_,_,_,Independent.jumped⟩),
    rejection rfl (Native.extendFair _ _) Examples.strict22 (.inr ⟨0,1,Independent.divided⟩)⟩

#assert_proof_axioms deny
#assert_proof_axioms pending
#assert_proof_axioms pendingBoth
#assert_proof_axioms staleJam
#assert_proof_axioms complete
#assert_proof_axioms rejection
#assert_proof_axioms beforeHole
#assert_proof_axioms rejectedBoth
#print axioms pendingBoth
#print axioms staleJam
#print axioms rejectedBoth
end Q1.Progress.Output.Dispatch.Late.Night.AM.Seven
