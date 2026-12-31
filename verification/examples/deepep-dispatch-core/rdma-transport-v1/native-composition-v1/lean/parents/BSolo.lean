import BClient

/-! From arbitrary reached worlds there is also a completion path that
never moves the second channel while the first one finishes. This uses
the Pair semantics with no cross-channel enabling assumptions. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {p : List Choice} {z : Pair.State} {c : D}
variable {v : Pair.Trace B}

def solo (B : Launch) (p : List Choice) (c : D) : Pair.Trace B :=
  let f := retain p (fun i => Choice.mk c (roundChoice (B.slice c) i))
  { state := fun n d => drive (B.slice d) (Pair.initial B d) (fun i => (f i).atChannel d) n
    offer := f
    origin := .initial
    step := fun _ => rfl }

structure Exclusive (B : Launch) (p : List Choice) (z : Pair.State) (c : D)
    (v : Pair.Trace B) : Prop where
  cold : v.state 0 = Pair.initial B
  saved : tape v.offer p.length = p
  anchor : v.state p.length = z
  choices : ∀ j, p.length ≤ j →
    v.offer j = Choice.mk c (roundChoice (B.slice c) j)
  quiet : ∀ j, p.length ≤ j → ∀ e, e ≠ c → v.state j e = z e
  alone : v.channel c = single (B.slice c) (p.map (fun k => k.atChannel c))
  fair : (v.channel c).Fair
  safe : ∀ n, AtTime v n

theorem soloTrace (ran : Global B p z) (c : D) : Exclusive B p z c (solo B p c) := by
  let v := solo B p c
  have keep : tape v.offer p.length = p := kept _ _
  have atZ : v.state p.length = z := by
    have run := allChannels v rfl p.length
    rw [keep] at run
    exact Option.some.inj (run.symm.trans ran)
  have next (j) (ge : p.length ≤ j) :
      v.offer j = Choice.mk c (roundChoice (B.slice c) j) :=
    past p (fun i => Choice.mk c (roundChoice (B.slice c) i)) ge
  let h := p.map (fun k => k.atChannel c)
  let u := single (B.slice c) h
  have eq : v.channel c = u := by
    have offers : (v.channel c).offer = u.offer := by
      funext j
      change (v.offer j).atChannel c = retain h (roundChoice (B.slice c)) j
      by_cases lt : j < p.length
      · change (retain p (fun i => Choice.mk c (roundChoice (B.slice c) i)) j).atChannel c = _
        simp [retain,h,lt]
      · rw [past h _ (by simpa [h] using Nat.le_of_not_gt lt),next j (Nat.le_of_not_gt lt)]
        simp [Choice.atChannel]
    have states : (v.channel c).state = u.state := by
      funext j
      induction j with
      | zero => rfl
      | succ j ih =>
        have step := (v.channel c).step j
        rw [offers,ih,u.step] at step
        exact (Option.some.inj step).symm
    have ext : ∀ w w' : Run (B.slice c), w.state = w'.state → w.offer = w'.offer → w = w' := by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl rfl
      rfl
    exact ext _ _ states offers
  refine ⟨rfl,keep,atZ,next,?_,eq,eq.symm ▸ singleFair (B.slice c) h,safeAt v rfl⟩
  intro j ge e ne
  induction ge with
  | refl => exact congrFun atZ e
  | @step j le ih =>
    have off : (v.offer j).channel ≠ e := by rw [next j le]; exact Ne.symm ne
    exact (Pair.isolated (v.step j) e off).trans ih

theorem Exclusive.advance (path : Exclusive B p z c v)
    (off : ¬ Complete (B.slice c) ((z c).cut (B.slice c))) :
    ∃ i, p.length ≤ i ∧ Advance v c i ∧
      (∀ j, p.length ≤ j → j ≤ i → (v.channel c).cut j = (z c).cut (B.slice c)) ∧
      ∀ j, p.length ≤ j → j ≤ i+1 → ∀ e, e ≠ c → v.state j e = z e := by
  have eq : (v.channel c).cut p.length = (z c).cut (B.slice c) :=
    congrArg (fun w : Pair.State => (w c).cut (B.slice c)) path.anchor
  obtain ⟨i,le,same,edge⟩ := (fairChannel path.cold path.fair).1 p.length (fun yes => off (eq ▸ yes))
  exact ⟨i,le,edge,fun _ a b => (same _ a b).trans eq,fun _ a _ => path.quiet _ a⟩

theorem Exclusive.ends (path : Exclusive B p z c v) :
    ∃ n, p.length < n ∧ Complete (B.slice c) ((v.channel c).cut n) ∧
      ∀ j, n ≤ j → v.state j c = v.state n c := by
  obtain ⟨k,after⟩ := (fairChannel path.cold path.fair).2
  exact ⟨max k (p.length+1),Nat.le_max_right _ _,(after _ (Nat.le_max_left _ _)).2⟩

#assert_proof_axioms soloTrace
#assert_proof_axioms Exclusive.advance
#assert_proof_axioms Exclusive.ends
end Q1.Progress.Native.Joint
