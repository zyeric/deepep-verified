import ScanReturns

/-! Consume the recurrence interface for reservations, sends, transport
and receives. No global clean suffix of samples is constructed here. -/
namespace Q1.Progress.Extra

variable {a : Input} {u : Run a} {n : Nat}

theorem senderTries (s : S) (schedule : u.Schedules (.pack s))
    (loads : ∀ t, Response u (.start s t) AnyTime (ExactAt u)) :
    Tx.Attempts a s (fun i => (u.state i).heads s) (fun i => (u.state i).tx s) := by
  constructor
  · intro t valid k active
    have offered := schedule (.start s t) (by simp [Work.uses])
    have repeated := repeatTry offered (i := k) (fun j hj => ⟨valid,active j hj⟩)
    obtain ⟨j,hj,⟨hit,_⟩,current⟩ := loads t repeated k
    refine ⟨j,hj,?_⟩
    dsimp only
    unfold ExactAt at current
    rw [u.next,hit,current]
    simp only [World.advance,Site.tx,ite_true]
    rfl
  · intro t d hit k active
    obtain ⟨j,hj,site⟩ := schedule (.mark s t d) (by simp [Work.uses]) k
      (fun l hl => ⟨hit,active l hl⟩)
    refine ⟨j,hj,?_⟩
    dsimp only
    rw [u.next j,site]
    simp only [World.advance,Site.tx,ite_true]

namespace Plateau
variable (h : Plateau u n)
include h

theorem eq (i) (hi : n ≤ i) : u.cut i = u.cut (i+1) :=
  (h.same i hi).trans (h.same (i+1) (by omega)).symm

theorem noPack (s) (schedule : u.Schedules (.pack s))
    (read : ∀ t, Response u (.start s t) AnyTime (ExactAt u)) :
    ¬ Ready a (u.cut n) (.pack s) := by
  rintro ⟨waiting,room⟩
  have late : Eventually fun i => ∀ d,
      (((u.state i).tx s).lane d).board.ready < a.total d s →
      (((u.state i).tx s).lane d).board.ready < (u.state i).heads s d + 4 := by
    refine ⟨n,fun i hi => ?_⟩
    change ∀ d, ((u.cut i).link d s).ready < a.total d s →
      ((u.cut i).link d s).ready < ((u.cut i).link d s).applied + 4
    rw [h.same i hi]
    exact room
  obtain ⟨k,done⟩ := Tx.finish (fun i => (u.sound i).tx s) (fun i => (u.sound i).credit s)
    (fun i => (u.move i).jobs s) (senderTries s schedule read) late
  have endAt : (u.cut (max k n)).joined s = true := done _ (Nat.le_max_left _ _)
  rw [h.same _ (Nat.le_max_right _ _),waiting] at endAt
  contradiction

theorem noSend (d s) (schedule : u.Schedules (.send d s))
    (read : Response u (.submit d s) AnyTime (sendValue u d s)) :
    ¬ Ready a (u.cut n) (.send d s) := by
  intro enabled
  have active (i) (hi : n ≤ i) : (u.state i).waiting a (.submit d s) := by
    change ((u.cut i).link d s).sent < a.total d s
    rw [h.same i hi]
    exact Nat.lt_of_lt_of_le enabled.1 ((u.valid n).links d s).readyBound
  have repeated := repeatTry (schedule _ (by simp [Work.uses])) active
  obtain ⟨i,hi,⟨fire,_⟩,enough⟩ := read repeated n
  have gap : Ready a (u.cut i) (.send d s) := by rw [h.same i hi]; exact enabled
  have diff : ((u.state i).wire d s).sent < ((u.state (i+1)).wire d s).sent := by
    rw [u.next i,fire,sameSubmit (u.sound i) (u.values i) d s (enough gap.2)]
    simp only [World.advance,Wire.sent_credit,Site.wire,and_self,ite_true]
    exact Wire.sendGrows gap
  exact (Nat.ne_of_lt diff) (congrArg (fun q => (q.link d s).sent) (h.eq i hi))

theorem noTransport (d s) :
    (u.Schedules (.deliver d s) → ¬ Ready a (u.cut n) (.deliver d s)) ∧
    (u.Schedules (.apply d s) → ¬ Ready a (u.cut n) (.apply d s)) := by
  constructor
  · intro schedule en
    have active (i) (hi : n ≤ i) : (u.state i).waiting a (.deliver d s) := by
      change Ready a (u.cut i) (.deliver d s)
      rw [h.same i hi]; exact en
    obtain ⟨i,hi,fire⟩ := schedule _ (by simp [Work.uses]) n active
    have diff : (u.state i).tails d s < (u.state (i+1)).tails d s := by
      rw [u.next i,fire]
      simp only [World.advance,World.tails,Wire.pub_credit,Site.wire,and_self,ite_true]
      exact ((u.sound i).wire d s).delivery (active i hi)
    exact Nat.ne_of_lt diff (congrArg (fun q => (q.link d s).published) (h.eq i hi))
  · intro schedule en
    have active (i) (hi : n ≤ i) : (u.state i).waiting a (.apply d s) := by
      change Ready a (u.cut i) (.apply d s)
      rw [h.same i hi]; exact en
    obtain ⟨i,hi,fire⟩ := schedule _ (by simp [Work.uses]) n active
    have diff : (u.state i).heads s d < (u.state (i+1)).heads s d := by
      rw [u.next i,fire]
      simp only [World.advance,World.heads,Wire.applied_credit,Site.wire,and_self,ite_true]
      exact ((u.sound i).wire d s).application (active i hi)
    exact Nat.ne_of_lt diff (congrArg (fun q => (q.link d s).applied) (h.eq i hi))

theorem noCopy (d r) (finish : u.Offered (.finishRead d r)) (i) (hi : n ≤ i) :
    ((u.state i).endp d r).copying = none := by
  let req j := ((u.state j).endp d r).copying
  cases waiting : req i with
  | none => exact waiting
  | some t =>
    have serve : u.Offered (receiverSite d r (req i)) := by rw [waiting]; exact finish
    have stay (j) (off : u.site j ≠ receiverSite d r (req j)) : req (j+1) = req j := by
      unfold req
      rw [u.next j]
      exact receiverFrame _ _ _ _ _ _ off
    have call (j) (_ : i ≤ j) (same : req j = req i) :
        (u.state j).waiting a (receiverSite d r (req i)) := by
      rw [waiting]
      exact show (req j).isSome = true by rw [same,waiting]; rfl
    obtain ⟨j,late,fire,same⟩ := Run.visit req (receiverSite d r) stay i serve call
    have hold := same.trans waiting
    have site : u.site j = .finishRead d r := by rw [fire,hold]; rfl
    have strict : ((u.state j).ports d r).done < ((u.state (j+1)).ports d r).done := by
      rw [u.next j,site]
      unfold req at hold
      simp only [World.advance,World.ports,Site.port,and_self,ite_true,Endpoint.tick,hold]
      exact (((u.sound j).endp d r).pull hold).2.2
    exact (Nat.ne_of_lt strict (congrArg (fun q => (q.port d r).done) (h.eq j (by omega)))).elim

theorem noConsume (d r) (supply : u.Schedules (.consume d r))
    (read : Response u (.receive d r) AnyTime (recvValue u d r)) :
    ¬ Ready a (u.cut n) (.consume d r) := by
  intro enabled
  have free := h.noCopy d r (supply _ (by simp [Work.uses]))
  have lag (i) (hi : n ≤ i) : ((u.state i).ports d r).done < ((u.state i).ports d r).tail := by
    rw [h.ports d i hi]; exact enabled
  have active (i) (hi : n ≤ i) : (u.state i).waiting a (.receive d r) :=
    ⟨free i hi,Nat.lt_of_lt_of_le (lag i hi) ((u.sound i).endp d r).bounds.limit.2.2⟩
  obtain ⟨i,hi,⟨fire,_⟩,fresh⟩ := read (repeatTry (supply _ (by simp [Work.uses])) active) n
  have good : ((u.state i).endp d r).window.done < min (u.values i (.nvlTail d r) 0)
      ((u.state i).endp d r).window.tail := Nat.lt_min.mpr ⟨fresh (lag i hi),lag i hi⟩
  have bad := free (i+1) (by omega)
  rw [u.next,fire] at bad
  simp [World.advance,Site.port,Endpoint.tick,free i hi,good] at bad

end Plateau
#assert_proof_axioms senderTries
#assert_proof_axioms Plateau.noSend
#assert_proof_axioms Plateau.noConsume
#assert_proof_axioms Plateau.noTransport
end Q1.Progress.Extra
