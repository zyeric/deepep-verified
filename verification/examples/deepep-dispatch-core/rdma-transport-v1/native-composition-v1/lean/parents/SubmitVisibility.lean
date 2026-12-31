import TailDriver

/-! An alternative read contract. The sender coordinator only needs to
see the first two unsubmitted ready tickets, or a last singleton. No
current-read condition is needed when the two prefixes coincide. -/
namespace Q1.Progress.Extra

def Enough (issued ready obs : Nat) :=
  issued < ready → min (issued+2) ready ≤ obs

theorem sameSend (x : Wire) (n ready obs) (le : ready ≤ n)
    (read : Enough x.sent ready obs) :
    x.attempt n ready (.submit obs) = x.attempt n ready (.submit ready) := by
  unfold Enough at read
  simp only [Wire.attempt,Nat.min_self]
  split
  · rename_i ok
    have allow : x.sent < ready ∧ (x.sent+2 ≤ ready ∨ ready = n) := by omega
    have eq : min (x.sent+2) (min obs ready) = min (x.sent+2) ready := by omega
    rw [eq,ite_eq_left allow]
  · split
    · exfalso; omega
    · rfl

variable {a : Input} {x : World} {u : Run a}

theorem sameSubmit (ok : x.Sound a) (read : Values) (d s)
    (short : Enough (x.wire d s).sent (x.ready d s) (read (.ready d s) 0)) :
    x.advance a (.submit d s) read = x.advance a (.submit d s) (current (x.cut a)) := by
  have wire (e t) :
      (x.wire e t).attempt (a.total e t) (x.ready e t) ((Site.submit d s).wire read e t) =
      (x.wire e t).attempt (a.total e t) (x.ready e t)
        ((Site.submit d s).wire (current (x.cut a)) e t) := by
    by_cases eq : d = e ∧ s = t
    · obtain ⟨rfl,rfl⟩ := eq
      simp only [Site.wire,and_self,ite_true]
      exact sameSend _ _ _ _ ((ok.tx s).bound d) short
    · simp [Site.wire,eq]
  simp only [World.advance,Site.tx,Site.port,reduceCtorEq,ite_false,wire]

/-- On non-submit instructions use the original eventual stable reads.
This is a value bound at the read attempt and cannot schedule an attempt. -/
def Sufficient (u : Run a) :=
  Eventually (fun i => match u.site i with
    | .submit d s => Enough ((u.state i).wire d s).sent ((u.state i).ready d s)
        (u.values i (.ready d s) 0)
    | _ => u.values i = current (u.cut i))

theorem weaker (v : u.Visible) : Sufficient u := by
  obtain ⟨n,latest⟩ := v.fresh
  refine ⟨n,fun i hi => ?_⟩
  dsimp only
  rw [latest i hi]
  split
  · exact fun _ => Nat.min_le_right _ _
  · rfl

/-- Auxiliary trace on the very same states. Only the *samples* after
the cutoff are replaced. Every original site and every clock index stay. -/
def replace (u : Run a) (n i : Nat) : Attempt :=
  if i < n then u.offer i else fresh (u.site i)

theorem shadow (h : Sufficient u) :
    ∃ v : Run a, v.state = u.state ∧ v.site = u.site ∧ v.Visible := by
  obtain ⟨n,obs⟩ := h
  have path (i) : World.tick a (replace u n i) (u.state i) = some (u.state (i+1)) := by
    by_cases early : i < n
    · simpa only [replace,early,ite_true] using u.step i
    have equal : (u.state i).advance a (u.site i) (u.values i) =
        (u.state i).advance a (u.site i) (current (u.cut i)) := by
      have read := obs i (Nat.le_of_not_gt early)
      dsimp only at read
      cases site : u.site i <;> rw [site] at read <;>
        first | exact sameSubmit (u.sound i) _ _ _ read | exact congrArg _ read
    rw [replace,ite_eq_right early,u.next,equal]
    simp only [World.tick,fresh,World.latestValues,Run.cut]
  let v : Run a := ⟨u.state, replace u n,u.origin,path⟩
  refine ⟨v,rfl,?_,?_⟩
  · funext i
    change (replace u n i).site = _
    unfold replace
    split <;> rfl
  · intro w l _
    refine ⟨n,fun i hi _ => ?_⟩
    have empty : (v.offer i).sample l = none := by
      change (replace u n i).sample l = none
      rw [replace,ite_eq_right (Nat.not_lt_of_ge hi)]
      rfl
    exact World.latestLane _ _ _ _ _ empty

theorem weakerFinish (workers : u.Workers) (read : Sufficient u)
    (transport : u.FairKind .transport) (copies : u.FairKind .copy) :
    Eventually (fun i => Complete a (u.cut i)) := by
  obtain ⟨v,state,site,visible⟩ := shadow read
  have lift (w) (h : u.FairKind w) : v.FairKind w := by
    simpa only [Run.FairKind,state,site] using h
  have done := (show v.Fair from
    ⟨lift _ workers.scheduled,visible,lift _ transport,lift _ copies⟩).terminates
  simpa only [Run.cut,state] using done

#assert_proof_axioms weaker
#assert_proof_axioms shadow
#assert_proof_axioms weakerFinish
end Q1.Progress.Extra
