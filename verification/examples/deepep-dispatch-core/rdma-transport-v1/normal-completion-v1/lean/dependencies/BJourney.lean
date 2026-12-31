import BSeenRows

/-! Name the actual clocks, once, for both arms of the fork. -/
namespace Q1.Progress.Native.Joint.Observe
open Routed (recorded)
variable {j : Journal} {c : D} {v w : Pair.Trace recorded} {x : Stamp}

structure Positions where
  pack : Nat
  lock : Nat
  mark : Nat
  submit : Nat
  publish : Nat
  zeroInspect : Nat
  zeroSkip : Nat
  zeroReport : Nat
  zeroVote : Nat
  sevenInspect : Nat
  sevenCopy : Nat
  sevenWait : Nat
  sevenReport : Nat
  sevenVote : Nat

structure Journey (j : Journal) (v : Pair.Trace recorded) (c : D) (x : Stamp) (p : Positions) : Prop where
  source : Epoch recorded c (v.channel c) 0 0 4 j.cut x
  reception : Payment j (v.channel c) x
  before : Prior recorded c (v.channel c) 0 0 0 x.issue x.amount 0 p.pack p.lock p.mark p.submit p.publish
  original : Kept j (v.channel c) p.pack ∧ Kept j (v.channel c) p.lock ∧ Kept j (v.channel c) p.mark
  zero : Ballot (v.channel c) 0 0 0 0 x.amount x.issue p.submit p.publish p.zeroInspect p.zeroSkip
    p.zeroReport p.zeroVote
  miss : Skips (v.channel c) 0 0 0 p.zeroSkip 0
  misses : Counted j (v.channel c) p.submit p.publish p.zeroInspect p.zeroSkip p.zeroReport p.zeroVote
  seven : Ballot (v.channel c) 0 0 7 0 x.amount x.issue p.submit p.publish p.sevenInspect p.sevenWait
    p.sevenReport p.sevenVote
  hit : p.sevenInspect < p.sevenCopy ∧ p.sevenCopy < p.sevenWait ∧
    Copies (v.channel c) 0 7 0 p.sevenCopy 0 ∧ Waits (v.channel c) 0 7 0 p.sevenWait 0
  takes : Counted j (v.channel c) p.submit p.publish p.sevenInspect p.sevenWait p.sevenReport p.sevenVote
  nvl : Kept j (v.channel c) p.sevenCopy ∧
    (line (v.channel c) p.sevenCopy).after.seven.tail = (line (v.channel c) p.sevenCopy).past.seven.tail + 1 ∧
    (v.channel c).event 0 7 p.sevenCopy =
      some (.copyToNvl 0 0 ((line (v.channel c) p.sevenCopy).past.seven.tail%4))

theorem journey (h : Captures j (v.channel c)) (paid : Epoch recorded c (v.channel c) 0 0 4 j.cut x) :
    ∃ p, Journey j v c x p := by
  obtain ⟨t,start,lock,release,post,arrive,prior,hp,pa,aj,
    ⟨b,f,e,z,k,take,bf,fe,copied,wait,_⟩,⟨b',e',z',k',skip,miss,_⟩⟩ := paid.routes.same
  have eq := ticketUnique prior.identity.hit (denseZero c).1
    (prior.identity.ticket.trans (denseZero c).2.symm)
  subst t
  have times := paid.aligned
  have clocks := take.path.clocks
  exact ⟨⟨start,lock,release,post,arrive,b',e',z',k',b,f,e,z,k⟩,paid,h.payment paid,prior,
    h.installed prior.install (show release < j.cut by omega) (.inl ⟨rfl,rfl⟩),skip,miss,
    h.row skip (by omega) (.inl rfl),take,⟨bf,fe,copied,wait⟩,
    h.row take (by omega) (.inr rfl),h.copied copied (show f < j.cut by omega)⟩

theorem Journey.unique {p q : Positions} (same : CommonPast (v.channel c) (w.channel c) j.cut)
    (a : Journey j v c x p) (b : Journey j w c x q) : p = q := by
  have steps := a.source.aligned
  have issue : x.issue ≤ j.cut := by omega
  have old := a.before.beforeIssue
  have copy := a.hit
  have times := a.seven.path.clocks
  have early : p.mark < j.cut := by omega
  have small : p.sevenCopy < j.cut := by omega
  obtain ⟨_,p1,p2,p3⟩ := same.install a.before.install early b.before.install
  obtain ⟨p4,p5,p6,p7,p8,p9⟩ := same.ballotEq issue a.zero b.zero
  obtain ⟨_,_,p10,p12,p13,p14⟩ := same.ballotEq issue a.seven b.seven
  have p11 := same.copyEq small copy.2.2.1 b.hit.2.2.1
  cases p; cases q
  simp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  subst_vars
  rfl

#assert_proof_axioms journey
#assert_proof_axioms Journey.unique
end Q1.Progress.Native.Joint.Observe
