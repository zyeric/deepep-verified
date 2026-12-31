import ActiveGraph
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Four
variable (x : Body) (e : A → Nat)

def seen (j : Nat) := max 1 (j/2)
def paid (h : Nat) := 4 ≤ h ∧ h%2 = 0 ∧ h ≤ 128

theorem tailRead (j : Nat) :
    (exec x e).readValue (.observe (seen j)) = endAt j := by
  change stop (seen j) = endAt j
  unfold stop seen endAt;omega

theorem pollRead (j : Nat) (lo : 4 ≤ j) :
    (exec x e).readValue (.poll (creditPoll j)) = headAt j := by
  change stop (max 1 (creditPoll j-2)) = _
  unfold stop headAt creditPoll;(repeat' split) <;> omega

def queue : Queue 128 (prog x e) (exec x e) where
  tail := tailCell
  signal := E.signal
  upto := stop
  batch j := j/2
  locate _ _ _ h := by unfold stop at h;omega
  published := by
    intro w wr eq
    rcases writes (x:=x) (baseWr wr) with ⟨z,rfl⟩|⟨j,b,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · exact .inl (ite_eq_left (.inr eq))
    · exact False.elim ((controls j b).2 eq)
    · exact .inr ⟨i,rfl,rfl,trivial⟩
    · simp [prog,addr,head,tailCell] at eq
  ordered _ _ lt _ := ⟨.keep (.signals lt) (by simp),by simp [time,stamp];omega⟩
  observe j := .observe (seen j)
  acquire j h := by
    refine ⟨?_,rfl,trivial,by rw [tailRead];unfold endAt;omega⟩
    change kind (.observe (seen j)) = .read
    have pos : seen j = (seen j-1)+1 := by unfold seen;omega
    rw [pos]
    simp [kind,access];unfold seen;omega
  compatible := by intros;trivial
  head := head
  ack h := .ack (h/2-1)
  paid := paid
  refunds := by
    intro w wr eq
    rcases writes (x:=x) (baseWr wr) with ⟨_,rfl⟩|⟨j,b,_,rfl⟩|⟨i,_,rfl⟩|⟨i,h,rfl⟩
    · exact .inl (ite_eq_left (.inl eq))
    · exact False.elim ((controls j b).1 eq)
    · simp [prog,addr,head,tailCell] at eq
    · have nz : i ≠ 0 := by rintro rfl; contradiction
      exact .inr ⟨stop i,congrArg E.ack (by unfold stop;omega),rfl,
        by unfold paid stop;omega,by unfold stop;omega⟩
  mid h _ lt := by change h/2-1 < 63;omega
  submit j h lt hp _ := by
    unfold paid at hp
    refine ⟨.keep (.releaseAt (by unfold seen;omega)) (by simp),?_⟩
    simp only [time,stamp,seen];split <;> omega
  poll j := .poll (creditPoll j)
  initial j := 2*(j/2)
  admit j lo hj := by
    have lo' : 2 ≤ creditPoll j := by unfold creditPoll;split <;> omega
    have hi' : creditPoll j < 64 := by unfold creditPoll;split <;> omega
    have activePoll : kind (.poll (creditPoll j)) = .read := by
      have ne : creditPoll j ≠ 3 := by unfold creditPoll;split <;> omega
      unfold kind;split <;> simp_all [access]
    refine ⟨activePoll,rfl,trivial,by omega,by omega,?_,?_,?_⟩
    · rw [pollRead x e j lo];unfold headAt;split <;> omega
    · have edge := Local.admission (j/2)
      rw [show creditPoll (2*(j/2)) = creditPoll j by unfold creditPoll;rw [show 2*(j/2)/2 = j/2 by omega]] at edge
      exact edge
    · simp only [time,stamp,creditPoll];split <;> omega
  scopes := by intros;trivial

theorem observed {rows : List Row} (h : aligned rows) : Observed (queue x e) rows := by
  intro j hj
  obtain ⟨_,g,t,_⟩ := slot h j hj
  exact ⟨(tailRead x e j).trans t.symm,fun lo => (pollRead x e j lo).trans g.symm⟩

-- Capacity test at the start of each two-ticket publication.
-- Credit retained from the preceding publication is checked first.
theorem pollNeeded (j : Nat) (hj : 4 ≤ j) :
    (4 - (2*(j/2) - headAt (j-2)) < 2 ↔ creditPoll j = j/2) ∧
    (creditPoll j ≠ j/2 → creditPoll j = creditPoll (j-2) ∧ headAt j = headAt (j-2)) ∧
    2 ≤ 4 - (2*(j/2) - headAt j) := by
  unfold creditPoll headAt
  (repeat' split) <;> omega

theorem retainedPoll :
    (queue x e).poll 4 = (queue x e).poll 7 ∧ kind (.poll 3) = .other ∧
    (prog x e).programOrder ((queue x e).poll 4) (.issue 7) ∧
    (prog x e).programOrder ((queue x e).poll 4) (.signal 3) :=
  ⟨rfl,rfl,⟨.reserve 7,by change time (.poll 2) < time (.issue 7);decide⟩,⟨.admission 3,by change time (.poll 2) < time (.signal 3);decide⟩⟩

#assert_proof_axioms pollNeeded
#assert_proof_axioms retainedPoll
#assert_proof_axioms observed
end Four
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
