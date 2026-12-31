import JointReread
import ScanOneBit

/-! Word-by-word visibility for the other instructions. The site is
retained: a different reader's poll is not evidence for this one. -/
namespace Q1.Progress.Extra

variable {a : Input} (u : Run a)

def Reads (k : Site) (w : Word) (l : L) (i : Nat) :=
  (u.state i).asks a l k = some w

def Sees (w : Word) (l : L) (i : Nat) := u.values i w l = w.value (u.cut i)

def Scalar (k : Site) (w : Word) (l : L) := Response u k (Reads u k w l) (Sees u w l)

open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)

def ReserveReads (s : S) := ∀ t d, Scalar u (.start s t) (.credit d s) (activeLane d)
def OwnerReads (d r) :=
  Scalar u (.run d r) (.nvlHead d r) 0 ∧
  ∀ s, Scalar u (.run d r) (.published d s) (activeLane s)

structure Ordinary : Prop where
  reserve : ∀ s, ReserveReads u s
  send : ∀ d s, Response u (.submit d s) AnyTime (sendValue u d s)
  consume : ∀ d r, Response u (.receive d r) AnyTime (recvValue u d r)
  owner : ∀ d r, OwnerReads u d r

variable {u}
theorem enoughAt {d s i} (now : ExactAt u i) : sendValue u d s i := by
  intro _ _
  unfold ExactAt at now
  rw [now]
  exact Nat.min_le_right _ _

theorem seenAt {d r i} (now : ExactAt u i) : recvValue u d r i := by
  intro h
  unfold ExactAt at now
  rw [now]; exact h

theorem ordinary (single : ∀ k w l, Scalar u k w l)
    (direct : ∀ k, Response u k AnyTime (ExactAt u)) : Ordinary u :=
  ⟨fun _ _ _ => single _ _ _,
   fun _ _ hits => (direct _ hits).weaken fun _ e => ⟨e.1,enoughAt e.2⟩,
   fun _ _ hits => (direct _ hits).weaken fun _ e => ⟨e.1,seenAt e.2⟩,
   fun _ _ => ⟨single _ _ _,fun _ => single _ _ _⟩⟩

theorem JointRetry.ordinary {m} (h : JointRetry u m) : Ordinary u := by
  apply Extra.ordinary
  · intro k w l hit t
    obtain ⟨i,hi,site,asked⟩ := hit t
    obtain ⟨j,late,_,same,who,now⟩ := h i
    refine ⟨j,by omega,⟨same.trans site,?_⟩,congrFun (congrFun now w) l⟩
    have x := who l
    rw [same,site] at x
    exact x.trans asked
  · intro k hit t
    obtain ⟨i,hi,site,_⟩ := hit t
    obtain ⟨j,late,_,same,_,now⟩ := h i
    exact ⟨j,by omega,⟨same.trans site,trivial⟩,now⟩

theorem ordinaryOfLatest (latest : u.Visible) : Ordinary u := by
  apply ordinary
  · intro k w l hit
    exact (hit.eventually latest.fresh).weaken fun _ e =>
      ⟨e.1,congrFun (congrFun e.2 w) l⟩
  · exact fun k hit => hit.eventually latest.fresh

namespace Admit
variable {s : S} {d : D} {t : Nat} {x : World}

def Allows (a : Input) (s : S) (d : D) (t : Nat) (x : World) :=
  a.ticket d s t < (x.tx s).cache d (Input.warp t) + 4

theorem demand (ready : x.waiting a (.start s t)) (hit : t ∈ a.tokens d s) :
    x.asks a (activeLane d) (.start s t) = some (.credit d s) ↔ ¬ Allows a s d t x := by
  have within : (activeLane d).val < 2 := d.isLt
  simp [World.asks,lane_source_active,within,hit,ready.2.1,ready.2.2,Allows]

theorem sticky (ready : x.waiting a (.start s t)) (old : Allows a s d t x) (k v) :
    Allows a s d t (x.advance a k v) := by
  have key (u) (other : Input.warp t = Input.warp u)
      (active : t < a.count s ∧ (x.tx s).packed t = false ∧ (x.tx s).prior a s t)
      (current : u < a.count s ∧ (x.tx s).packed u = false ∧ (x.tx s).prior a s u) :
      t = u := by
    have me : Tx.Current a s (x.tx s) t := World.startCurrent active
    have you : Tx.Current a s (x.tx s) u := World.startCurrent current
    exact me.unique you ⟨fun _ _ => rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩ other
  unfold Allows at old ⊢
  simp only [World.advance]
  cases k with
  | start e u =>
    by_cases sender : e = s
    · subst e
      simp only [Site.tx,ite_true,Tx.attempt]
      split
      · rename_i pending
        by_cases same : Input.warp t = Input.warp u
        · obtain rfl := key u same ready pending
          simp [Tx.reserve,Tx.sample,Nat.not_le.mpr old,old]
        · simp [Tx.reserve,same,old]
      · exact old
    · simpa [Site.tx,sender,Tx.attempt] using old
  | mark e u col =>
    simp only [Site.tx]
    split
    · simp only [Tx.attempt]; split <;> exact old
    · exact old
  | _ => exact old

theorem grant (ready : x.waiting a (.start s t)) (hit : t ∈ a.tokens d s)
    (want : ¬ Allows a s d t x) (fits : a.ticket d s t < x.heads s d + 4)
    (v : Values) (reply : v (.credit d s) (activeLane d) = x.heads s d) :
    Allows a s d t (x.advance a (.start s t) v) := by
  unfold Allows at want ⊢
  have pending : t < a.count s ∧ (x.tx s).packed t = false ∧ (x.tx s).prior a s t := ready
  simp [World.advance,Site.tx,Tx.attempt,pending.1,pending.2.1,pending.2.2,Tx.reserve,
    Tx.sample,hit,Nat.le_of_not_gt want,reply,fits]

end Admit

#assert_proof_axioms JointRetry.ordinary
#assert_proof_axioms ordinaryOfLatest
#assert_proof_axioms Admit.sticky
#assert_proof_axioms Admit.grant
end Q1.Progress.Extra
