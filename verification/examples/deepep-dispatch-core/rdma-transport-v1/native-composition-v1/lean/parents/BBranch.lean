import BLocate

namespace Q1.Progress.Native.Joint.Locate
open Extra.Fifo (issued)
open Trial (launch Defect)
variable {v w : Pair.Trace launch} {c : D} {s : S} {i j m fuel : Nat}

def sent (s : S) (m : Nat) (x : World) := decide (m ≤ (x.scan 0).issued s)

def locateIssue (c : D) (s : S) (m fuel : Nat) :=
  search (launch.slice c) (sent s m) (offers (Pair.order launch) c)
    ⟨0,World.initial (launch.slice c)⟩ fuel

theorem whereIssued (h : Defect c s v i)
    (out : Permitted launch c (v.channel c) 0 s 4 (i+1) j i (i+1) 4 m) :
    (locateIssue c s m (i+1)).attempts = j+1 := by
  let p := locateIssue c s m (i+1)
  have result : Located (baseline c) (sent s m) (i+1) p :=
    locate (baseline c) _ _
  have cover := out.bill.actual.cover
  have prior := cover.before
  have low : issued (v.channel c) 0 s j < m :=
    Nat.lt_of_lt_of_eq cover.issue.1 cover.issue.2
  have lo : j < p.attempts := by
    apply Nat.lt_of_not_ge
    intro le
    have rising : issued (v.channel c) 0 s p.attempts ≤ issued (v.channel c) 0 s j :=
      (((v.channel c).grows le).link 0 s).issued
    have reached := result.earlyStop (by omega)
    rw [result.pos,belongs h _ (by omega)] at reached
    have bound : m ≤ issued (v.channel c) 0 s p.attempts := of_decide_eq_true reached
    omega
  have hi : p.attempts ≤ j+1 := by
    apply Nat.le_of_not_gt
    intro lt
    have before := result.earlier (j+1) lt
    rw [belongs h _ (by omega)] at before
    have eq : ((v.state (j+1) c).scan 0).issued s = m := cover.issue.2
    simp [sent,eq] at before
  exact Nat.le_antisymm hi lo

def accept (s : S) (x : World) := (x.tx s).packed 4
def observed (s : S) (x : World) := (x.tx s).cache 0 (Input.warp 4)

structure Finding where
  channel : Nat
  source : Nat
  issueStep : Nat
  applyStep : Nat
  packStep : Nat
  afterCut : Nat
  applied : Nat
  oldCache : Nat
  staleCache : Nat
  freshCache : Nat
  stalePacked : Bool
  freshPacked : Bool
  deriving Lean.ToJson

def run (c : D) (s : S) (fuel : Nat) : Option Finding :=
  let p := find c s fuel
  if paid s p.world then
    let m := p.world.heads s 0
    let j := (locateIssue c s m p.attempts).attempts - 1
    let stale := step (launch.slice c) p.world (Trial.ask s 1)
    let live := step (launch.slice c) p.world (fresh (.start s 4))
    some ⟨c.val,s.val,j,p.attempts-1,p.attempts,p.attempts+1,m,observed s p.world,
      observed s stale,observed s live,accept s stale,accept s live⟩
  else none

theorem actual (h : Contrast c s v w i)
    (out : Permitted launch c (v.channel c) 0 s 4 (i+1) j i (i+1) 4 m)
    (enough : paid s (find c s fuel).world = true) :
    run c s fuel = some ⟨c.val,s.val,j,i,i+1,i+2,m,0,1,m,true,true⟩ := by
  have issue := whereIssued h.bad out
  have old : (v.channel c).offer (i+1) = Trial.ask s 1 := by
    change (v.offer (i+1)).atChannel c = _
    rw [h.bad.chosen]; simp [Choice.atChannel]
  have freshAt : (w.channel c).offer (i+1) = fresh (.start s 4) := by
    change (w.offer (i+1)).atChannel c = _
    rw [h.other.selected]; simp [Trial.chooseFresh,Choice.atChannel]
  have lower : step (launch.slice c) (v.state (i+1) c) (Trial.ask s 1) = v.state (i+2) c := by
    rw [← old]; exact step_eq (v.channel c) _
  have upper : step (launch.slice c) (v.state (i+1) c) (fresh (.start s 4)) = w.state (i+2) c := by
    rw [← freshAt,← h.other.sameWorld (i+1) (Nat.le_refl _)]
    exact step_eq (w.channel c) _
  have empty : observed s (v.state (i+1) c) = 0 := by
    change (((v.channel c).state (i+1)).tx s).cache 0 _ = 0
    rw [h.bad.firstPayment.unchanged]
    exact (h.bad.firstPayment.small i (Nat.le_refl _)).cache _
  have amount : (v.state (i+1) c).heads s 0 = m := out.bill.actual.cover.amount.2
  obtain ⟨time,atRead⟩ := first h.bad enough
  have eq : observed s (w.state (i+2) c) = m := h.other.reads.trans amount
  have one : observed s (v.state (i+2) c) = 1 := (h.bad.persistent _ (Nat.le_refl _)).1
  have a : accept s (v.state (i+2) c) = true := h.bad.reuse.2
  have b : accept s (w.state (i+2) c) = true := h.other.alternate.2
  unfold run
  simp only [enough,ite_true]
  simp only [time,atRead,lower,upper,amount,issue,empty,one,eq,a,b,Nat.add_sub_cancel]

theorem certifies {f : Finding} (result : run c s fuel = some f) :
    ∃ v w i j m, Contrast c s v w i ∧
      Permitted launch c (v.channel c) 0 s 4 (i+1) j i (i+1) 4 m ∧
      Permitted launch c (w.channel c) 0 s 4 (i+1) j i (i+1) 4 m ∧
      f = ⟨c.val,s.val,j,i,i+1,i+2,m,0,1,m,true,true⟩ := by
  have enough : paid s (find c s fuel).world = true := by
    apply Classical.byContradiction
    intro no
    simp [run,no] at result
  obtain ⟨v,w,i,fork⟩ := contrast c s
  obtain ⟨j,m,_,left,right,_⟩ := fork.same
  exact ⟨_,_,_,_,_,fork,left,right,Option.some.inj (result.symm.trans (actual fork left enough))⟩

#assert_proof_axioms whereIssued
#assert_proof_axioms actual
#assert_proof_axioms certifies
end Q1.Progress.Native.Joint.Locate
