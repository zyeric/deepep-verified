import BIndexedPair

/-! Name both times from the B journal inside the very invoice that
justified the reuse. The first report crossing is kept even if the
F2 ballot refers to a later larger report. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
open Extra.Fifo (report)
variable {a : Input} {u : Run a} {c d : D} {s : S} {r : R} {xs : List Lift.Global}
  {q m j p l b e z poll : Nat} {index : Fin (Lift.col s xs).length}

def VotedAt (u : Run a) (c d : D) (s : S) (r : R) (xs : List Lift.Global)
    (m : Nat) (index : Fin (Lift.col s xs).length) (z poll : Nat) :=
  let votes := (Lift.col s xs).take index.val
  ∃ k i f write,
    ForwardCredit.Vote (CreditBridge.spec a c d s) votes r m k i ∧
    ForwardCredit.Cut (CreditBridge.spec a c d s) (votes.take i.val) r k f ∧
    Lift.During u c d write xs f.val ∧ Lift.During u c d poll xs i.val ∧
    Lift.Stored u d s r write k ∧ Lift.Choice u d s r poll k (votes.get i).action ∧
    z ≤ write ∧ write < poll ∧ (z = write ↔ report u d s r (z+1) = k)

theorem position (row : Ballot u d s r q m j p l b e z poll)
    (h : JoinedBallot u c d s r xs q m j index) : VotedAt u c d s r xs m index z poll := by
  obtain ⟨k,i,f,w,v,_,_,_,_,y,other,dec,source,prior,act,seen,store,_,choice,le,_,eq⟩ := h
  have self : CommonPast u u j := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨_,_,_,_,rfl,rfl⟩ := self.ballotEq (Nat.le_refl _) row other
  exact ⟨k,i,f,w,dec,source,act,seen,store,choice,le,prior,eq⟩

namespace Archive
open Routed (recorded)
open Observe (Journal Journey Positions line whole)
variable {v : Pair.Trace recorded} {log : Journal} {x : Stamp} {clock : Positions}
  {fs : List Lift.Global} {t : Lift.P}

def PairedVotes (u : Run (recorded.slice c)) (x : Stamp) (clock : Positions)
    (fs : List Lift.Global) :=
  ∃ a f act z, Lift.Occurs u c 0 x.mark 0 fs a f act z ∧
    ForwardCredit.Pipeline.joint act 0 = .land (Input.warp x.token) 4 ∧
    ∃ bill l m j, ForwardCredit.Origin (CreditBridge.spec (recorded.slice c) c 0 0)
      (Lift.col 0 f) (Input.warp x.token) ((a.input 0).cache (Input.warp x.token)) bill l m j ∧
      bill.post.head = x.amount ∧ Lift.During u c 0 x.issue f l.val ∧
      Lift.During u c 0 x.apply f m.val ∧ Lift.During u c 0 x.read f j.val ∧
      VotedAt u c 0 0 0 f x.amount l clock.zeroReport clock.zeroVote ∧
      VotedAt u c 0 0 7 f x.amount l clock.sevenReport clock.sevenVote

theorem paired (h : Journey log v c x clock)
    (a : Aligned recorded c (v.channel c) 0 0 log.cut 4 0 x fs) :
    PairedVotes (c := c) (v.channel c) x clock fs := by
  obtain ⟨p,f,act,z,occ,edge,bill,l,m,j,root,value,_,_,charge,pay,read,rows⟩ := a.write
  exact ⟨p,f,act,z,occ,edge,bill,l,m,j,root,value,charge,pay,read,
    position h.zero (rows 0),position h.seven (rows 7)⟩

#assert_proof_axioms paired
end Archive
#assert_proof_axioms position
end Q1.Progress.Native.Joint.Mapping
