import BFrozenEvents

/-! Branching at a still-incomplete prefix. The two suffixes have the
identical past and different actual completion properties. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {p : List Choice} {z : Pair.State} {v w : Pair.Trace B} {c e : D}

structure Fork (B : Launch) (p : List Choice) (z : Pair.State) (c e : D)
    (v w : Pair.Trace B) : Prop where
  ran : Global B p z
  distinct : c ≠ e
  off : ¬ Complete (B.slice c) ((z c).cut (B.slice c))
  actual : Continuation B p z v
  other : Exclusive B p z e w
  common : ∀ d, CommonPast (v.channel d) (w.channel d) p.length
  next : ∃ i, p.length ≤ i ∧ Advance v c i ∧ (v.channel c).cut (i+1) ≠ (w.channel c).cut (i+1)
  finishes : Eventually (CompleteHistory v)
  missing : ¬ (w.channel c).Fair
  never : ∀ n, ¬ Complete (B.slice c) ((w.channel c).cut n) ∧ ¬ End w n
  peer : Eventually (fun i => Complete (B.slice e) ((w.channel e).cut i))

theorem forkAt (ran : Global B p z) (path : Continuation B p z v) (different : c ≠ e)
    (off : ¬ Complete (B.slice c) ((z c).cut (B.slice c))) :
    Fork B p z c e v (solo B p e) := by
  let w := solo B p e
  have only := soloTrace ran e
  have cold := path.properties.cold
  have atP : (v.channel c).cut p.length = (z c).cut (B.slice c) :=
    congrArg (fun s : Pair.State => (s c).cut (B.slice c)) path.anchor
  have quiet (i) (ge : p.length ≤ i) : (w.channel c).cut i = (z c).cut (B.slice c) :=
    congrArg (fun x : World => x.cut (B.slice c)) (only.quiet i ge c different)
  have away : ¬ (w.channel c).Fair := by
    intro fair
    obtain ⟨k,ends⟩ := fair.terminates
    have stopped : Complete (B.slice c) ((w.channel c).cut (max k p.length)) := ends (max k p.length) (Nat.le_max_left _ _)
    rw [quiet _ (Nat.le_max_right _ _)] at stopped
    exact off stopped
  refine ⟨ran,different,off,path,only,samePast cold only.cold (path.same.trans only.saved.symm),
    ?_,((combined v cold).2.2 path.fair).2,away,?_,only.fair.terminates⟩
  · obtain ⟨i,ge,same,a⟩ := path.properties.change c p.length (by rwa [atP])
    refine ⟨i,ge,a,?_⟩
    rw [quiet _ (by omega),← atP,← same i ge (Nat.le_refl _)]
    exact a.effective.strict
  · exact fun _ => ⟨fun done => away (fairAfter done),fun endAt => away (fairAfter (endAt.done.complete c))⟩

theorem Fork.tape (x : Fork B p z c e v w) : Realizes v p ∧ Realizes w p :=
  ⟨⟨x.actual.properties.cold,x.actual.same⟩,⟨x.other.cold,x.other.saved⟩⟩

#assert_proof_axioms forkAt
#assert_proof_axioms Fork.tape
end Q1.Progress.Native.Joint
