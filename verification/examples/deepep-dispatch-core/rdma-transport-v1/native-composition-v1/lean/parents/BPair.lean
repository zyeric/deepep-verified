import BContinue

/-! Preserve both channels' common clock even across unselected (idle) steps. -/
namespace Q1.Progress.Native
variable {b : Launch} {p : List Choice} {z : Pair.State}

def extend (b : Launch) (p : List Choice) : Pair.Trace b :=
  let f := retain p (Pair.choose b)
  { state := fun i c => drive (b.slice c) (Pair.initial b c) (fun j => (f j).atChannel c) i
    offer := f
    origin := .initial
    step := fun _ => rfl }

theorem extendFair (b : Launch) (p : List Choice) : (extend b p).Fair := by
  intro c
  let u := (extend b p).channel c
  have after (i) (hi : p.length ≤ i) : u.offer i = (Pair.choose b i).atChannel c :=
    congrArg (fun k : Choice => k.atChannel c) (past p (Pair.choose b) hi)
  have serviced (w) : u.FairKind w := by
    intro k _ t active
    have mem := listed (active t (Nat.le_refl _))
    have member : (c,k) ∈ Pair.order b := List.mem_flatMap.mpr
      ⟨c,List.mem_finRange _,List.mem_map.mpr ⟨k,mem,rfl⟩⟩
    obtain ⟨j,hj,hit⟩ := repeats (0,.idle) member (max p.length t)
    refine ⟨j,by omega,?_⟩
    change (u.offer j).site = k
    rw [after j (by omega)]
    simp [Choice.atChannel,Pair.choose,hit,fresh]
  refine ⟨serviced _,?_,serviced _,serviced _⟩
  intro w l _
  refine ⟨p.length,fun i hi _ => ?_⟩
  change u.values i w l = _
  rw [Run.values,after i hi]
  apply World.latestLane
  unfold Choice.atChannel
  split <;> rfl

theorem preserve (ran : Global b p z) :
    let v := extend b p
    v.state 0 = Pair.initial b ∧ tape v.offer p.length = p ∧ v.state p.length = z := by
  have saved := kept p (Pair.choose b)
  have path := allChannels (extend b p) rfl p.length
  change Global b (tape (retain p (Pair.choose b)) p.length) _ at path
  rw [saved] at path
  exact ⟨rfl,saved,Option.some.inj (path.symm.trans ran)⟩

theorem coldChannel (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (c : D) :
    (v.channel c).state 0 = World.initial (b.slice c) :=
  congrFun cold c

theorem persists (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    {n : Nat} (fin : v.Finished n) {j : Nat} (later : n ≤ j) : v.Finished j := by
  have h := fin.stays j later
  have done (c) : Complete (b.slice c) ((v.channel c).cut j) := by
    change Complete (b.slice c) ((v.state j c).cut (b.slice c))
    rw [h]
    exact fin.complete c
  refine ⟨by have := fin.nonempty; omega,allChannels v cold j,done,
    fun c d r => (v.channel c).account (coldChannel v cold c) d r ((done c).retired d r),?_,?_,?_,?_⟩
  · rw [h]; exact fin.drained
  · rw [h]; exact fin.inputs
  · rw [h]; exact fin.returned
  · intro k hk
    exact (fin.stays k (Nat.le_trans later hk)).trans h.symm

theorem sustained (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (fair : v.Fair) :
    Eventually v.Finished := by
  obtain ⟨n,f⟩ := v.actualFinish cold fair
  exact ⟨n,fun _ h => persists v cold f h⟩

/-- A strict cut change is stronger than selecting a scheduled site or
advancing an internal microstate. The other channel stays identical. -/
structure Effective (v : Pair.Trace b) (c : D) (i : Nat) : Prop where
  chosen : (v.offer i).channel = c
  grows : Grows ((v.channel c).cut i) ((v.channel c).cut (i+1))
  strict : (v.channel c).cut (i+1) ≠ (v.channel c).cut i
  isolated : ∀ e, e ≠ c → v.state (i+1) e = v.state i e

theorem active (v : Pair.Trace b) (fair : v.Fair) (c : D) (n : Nat)
    (off : ¬ Complete (b.slice c) ((v.channel c).cut n)) :
    ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → (v.channel c).cut j = (v.channel c).cut n) ∧
      Effective v c i := by
  obtain ⟨i,h,eq,mono,ne⟩ := changeOn (v.channel c) (fair c) n off
  have choice : (v.offer i).channel = c := by
    apply Classical.byContradiction
    intro other
    exact ne (congrArg (fun x : World => x.cut (b.slice c)) (Pair.isolated (v.step i) c other))
  exact ⟨i,h,eq,choice,mono,ne,fun e h =>
    Pair.isolated (v.step i) e (fun same => h (same.symm.trans choice))⟩

#assert_proof_axioms extendFair
#assert_proof_axioms preserve
#assert_proof_axioms coldChannel
#assert_proof_axioms persists
#assert_proof_axioms sustained
#assert_proof_axioms active
end Q1.Progress.Native
