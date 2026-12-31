import PollStage

namespace Q1.Progress.Extra.Poll
open N9.ForwarderBatch (State)
open N9.CoordinatorWindow.Projected (activeLane)

/-- The two possible load instructions of an owner. One scalar is
requested at most. The first word is private to this reader, the second
shared with seven other readers. -/
def Query (a : Input) (d : D) (r : R) (x : State) (w : Word) (l : L) :=
  (x.phase = .nvlRoom ∧ ¬ x.hasNvlRoom (a.cfg d r) ∧ l = 0 ∧ w = .nvlHead d r) ∨
  (x.phase = .poll ∧ x.readsRdmaTail ∧ l = activeLane x.candidate ∧
    w = .published d x.candidate)

variable {a : Input} {u : Run a} {d : D} {r : R} {x y : State} {w v : Word} {l k : L}
  {n i j : Nat}

theorem asks (z : World) :
    z.asks a l (.run d r) = some w ↔ Query a d r (z.endp d r).owner w l := by
  cases phase : (z.endp d r).owner.phase <;> simp [World.asks,Query,phase,State.readsRdmaTail]
  all_goals grind

theorem unique (p : Query a d r x w l) (q : Query a d r x v k) : v = w ∧ k = l := by
  rcases p with ⟨h,_,rfl,rfl⟩ | ⟨h,_,rfl,rfl⟩ <;>
    rcases q with ⟨g,_,rfl,rfl⟩ | ⟨g,_,rfl,rfl⟩ <;> simp_all

theorem service (read : OwnerReads u d r) (p : Query a d r x w l) :
    Scalar u (.run d r) w l := by
  rcases p with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩
  · exact read.1
  · exact read.2 _

theorem atRun (p : Query a d r x w l) : ownerSite d r x = .run d r := by
  rcases p with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [ownerSite,Forward.waiting,h]

theorem now (site : u.site i = .run d r)
    (reply : ∀ v k, Query a d r (u.owner d r i) v k → Sees u v k i) : ExactAt u i := by
  funext v k
  by_cases asked : (u.state i).asks a k (.run d r) = some v
  · exact reply v k ((asks _).mp asked)
  · simp only [Run.values,World.values,show (u.offer i).site = .run d r from site,
      ite_eq_right asked,current,Run.cut]

theorem rotate (x y : State) (same : x.candidate = y.candidate) : x.lastPoll = y.lastPoll := by
  have key (a b : S) :
      Fin.ofNat 2 (a.val + N9.ForwarderBatch.program.sourceAdvance) =
      Fin.ofNat 2 (b.val + N9.ForwarderBatch.program.sourceAdvance) → a = b := by
    decide +revert
  exact key _ _ same

theorem agree (flat : Plateau u n) (late : n ≤ i) (le : i ≤ j)
    (left : Query a d r (u.owner d r i) w l) (right : Query a d r (u.owner d r j) w l)
    (head pub) :
    Forward.step (a.cfg d r) (u.owner d r i) head pub =
      Forward.step (a.cfg d r) (u.owner d r j) head pub := by
  rcases left with ⟨hx,nx,_,rfl⟩ | ⟨hx,_,_,rfl⟩ <;>
    rcases right with ⟨hy,ny,_,eq⟩ | ⟨hy,_,_,eq⟩
  · have base := (unchanged flat d r late le (by rw [hx,hy])).1 hx
    simp only [Forward.step,hx,hy,ite_eq_right nx,ite_eq_right ny]
    exact congrArg (fun z : State => {z with phase := .nvlRoom, nvlHead := head}) base
  · contradiction
  · contradiction
  · have base := (unchanged flat d r late le (by rw [hx,hy])).2 hx
    have same := rotate (u.owner d r i) (u.owner d r j) (by injection eq)
    have id := congrArg (fun z : State => {z with lastPoll := (u.owner d r i).lastPoll}) base
    have owners : u.owner d r i = u.owner d r j := by
      change u.owner d r i = { u.owner d r j with lastPoll := (u.owner d r i).lastPoll } at id
      rw [same] at id
      exact id
    rw [owners]

/-- Cofinal fresh effects on this owner, with no requirement that the
fetched head at a previous poll or the last selected source be fixed. -/
theorem replies (flat : Plateau u n) (read : OwnerReads u d r) (ordinary : ownerSite d r x = .run d r)
    (hits : Often (SameTry u (.run d r) (fun i => u.owner d r i = x))) :
    Often (fun j => u.site j = ownerSite d r (u.owner d r j) ∧
      ExactAt u j ∧ ∀ head pub, Forward.step (a.cfg d r) x head pub =
        Forward.step (a.cfg d r) (u.owner d r j) head pub) := by
  by_cases asked : ∃ w l, Query a d r x w l
  · obtain ⟨w,l,request⟩ := asked
    have actual : Often (SameTry u (.run d r) (Reads u (.run d r) w l)) := by
      apply hits.weaken
      intro i visit
      refine ⟨visit.1,(asks _).mpr ?_⟩
      exact show Query a d r (u.owner d r i) w l by rw [visit.2]; exact request
    have visits := service read request actual
    intro t
    obtain ⟨i,late,_,same⟩ := hits n
    obtain ⟨j,hj,⟨fire,query⟩,ok⟩ := visits (max i t)
    have other : Query a d r (u.owner d r j) w l := (asks _).mp query
    refine ⟨j,by omega,fire.trans (atRun other).symm,now fire ?_,?_⟩
    · intro v k p
      obtain ⟨rfl,rfl⟩ := unique other p
      exact ok
    · rw [← same] at request ⊢
      exact agree flat late (by omega) request other
  · apply hits.weaken
    intro i visit
    refine ⟨?_,now visit.1 ?_,by rw [visit.2]; intros; rfl⟩
    · rw [visit.1,visit.2,ordinary]
    · intro v k request
      rw [visit.2] at request
      exact (asked ⟨v,k,request⟩).elim

#assert_proof_axioms asks
#assert_proof_axioms agree
#assert_proof_axioms replies
end Q1.Progress.Extra.Poll
