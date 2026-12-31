import O1Native
import O1Turnover

/-! Labels use actual operations in an arbitrary trace. A copy without
a wait, release or consumer is still a label. Only a receiver event needs
a completed line, always with a finite witness. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
set_option maxHeartbeats 1200000
variable {B : Launch} {v : Pair.Trace B}

structure Issue (v : Pair.Trace B) where
  d : D
  r : R
  item : Item
  member : item.token ∈ (B.slice item.point.channel).tokens d item.source
  locate : (B.slice item.point.channel).ticket d item.source item.token = item.ticket
  action : Copy (v.channel item.point.channel) d r item.source item.ticket item.point.index item.clock

structure Ended (v : Pair.Trace B) where
  issue : Issue v
  time : Clocks
  evidence : ∃ n, Line v issue.d issue.r n issue.item time

abbrev Owner := D × D × R
def Issue.owner (i : Issue v) : Owner := (i.d,i.item.point.channel,i.r)
def Issue.j (i : Issue v) := i.item.point.index
def Issue.start (i : Issue v) := i.item.clock
def Ended.last (e : Ended v) := e.time.finish

theorem actualCopy {d c : D} {r : R} {s : S} {q j i : Nat}
    (a : Copy (v.channel c) d r s q j i) :
    ∃ x : Issue v, x.owner = (d,c,r) ∧ x.j = j ∧ x.start = i ∧
      x.item.source = s ∧ x.item.ticket = q := by
  obtain ⟨t,m,b⟩ := (B.slice c).atTicket a.range
  exact ⟨⟨d,r,⟨⟨c,j⟩,s,q,t,i⟩,m,b,a⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem Issue.key (i k : Issue v) (owner : i.owner = k.owner) (same : i.j = k.j) : i = k := by
  rcases i with ⟨d,r,⟨⟨c,j⟩,s,q,t,b⟩,m,l,a⟩
  rcases k with ⟨d',r',⟨⟨c',j'⟩,s',q',t',b'⟩,m',l',a'⟩
  simp only [Issue.owner,Issue.j,Prod.mk.injEq] at owner same
  obtain ⟨rfl,rfl,rfl⟩ := owner
  subst j'
  obtain ⟨rfl,rfl,rfl⟩ := a.sameOutput a'
  have eq := ticketUnique m m' (l.trans l'.symm)
  dsimp only at eq
  subst t'
  rfl

theorem Issue.before (i k : Issue v) (owner : i.owner = k.owner) (lt : i.j < k.j) :
    i.start < k.start := by
  rcases i with ⟨d,r,⟨⟨c,j⟩,s,q,t,b⟩,m,l,a⟩
  rcases k with ⟨d',r',⟨⟨c',j'⟩,s',q',t',b'⟩,m',l',a'⟩
  simp only [Issue.owner,Prod.mk.injEq] at owner
  obtain ⟨rfl,rfl,rfl⟩ := owner
  exact crosses (issuedMono _ _ _) a.output (Nat.lt_of_lt_of_eq lt a'.index.symm)

theorem Ended.key (e f : Ended v) (eq : e.issue = f.issue) : e = f := by
  rcases e with ⟨i,t,⟨n,l⟩⟩
  rcases f with ⟨k,u,⟨m,r⟩⟩
  dsimp only at eq
  subst k
  have same := l.unique r
  subst u
  rfl

theorem Ended.after (e : Ended v) : e.issue.start < e.last := by
  obtain ⟨n,l⟩ := e.evidence
  change e.issue.item.clock < e.time.finish
  have := l.action
  have o := l.ordered
  omega

theorem Ended.byTime (e : Ended v) (n : Nat) :
    e.last < n ↔ Actual v e.issue.d e.issue.r n e.issue.item := by
  obtain ⟨m,l⟩ := e.evidence
  exact ⟨fun lt => ⟨e.issue.member,e.issue.locate,e.issue.action,l.path.included lt⟩,
    fun a => crosses (takenMono _ _ _) l.path.finish a.consumed⟩

theorem Issue.atEnd (cold : v.state 0 = Pair.initial B) (i : Issue v) (n : Nat) :
    Consumed v i.d i.r n i.item.point ↔ ∃ e : Ended v, e.issue = i ∧ e.last < n := by
  constructor
  · intro h
    obtain ⟨t,l⟩ := line cold (show Actual v i.d i.r n i.item from ⟨i.member,i.locate,i.action,h⟩)
    exact ⟨⟨i,t,⟨n,l⟩⟩,rfl,l.ended⟩
  rintro ⟨e,rfl,lt⟩
  exact ((e.byTime n).mp lt).consumed

/-- Reusing a slot forces consumption of its predecessor even if the
*new* issue will never complete. No fair extension is used. -/
theorem Issue.recycle (cold : v.state 0 = Pair.initial B) (i k : Issue v)
    (owner : i.owner = k.owner) (lt : i.j < k.j) (slot : i.j%4 = k.j%4) :
    ∃ e : Ended v, e.issue = i ∧ e.last < k.start := by
  apply (i.atEnd cold _).mp
  rcases i with ⟨d,r,⟨⟨c,j⟩,s,q,t,b⟩,m,l,a⟩
  rcases k with ⟨d',r',⟨⟨c',j'⟩,s',q',t',b'⟩,m',l',a'⟩
  simp only [Issue.owner,Issue.j,Prod.mk.injEq] at owner lt slot
  obtain ⟨rfl,rfl,rfl⟩ := owner
  obtain ⟨space,head⟩ := a'.space
  change j < taken (v.channel c) d r b'
  dsimp only at space head
  omega

theorem Ended.reuse (e : Ended v) (k : Issue v) (owner : e.issue.owner = k.owner)
    (lt : e.issue.j < k.j) (slot : e.issue.j%4 = k.j%4) : e.last < k.start := by
  rcases e with ⟨⟨d,r,⟨⟨c,j⟩,s,q,t,b⟩,m,l,a⟩,time,⟨n,h⟩⟩
  rcases k with ⟨d',r',⟨⟨c',j'⟩,s',q',t',b'⟩,m',l',a'⟩
  simp only [Issue.owner,Prod.mk.injEq] at owner
  obtain ⟨rfl,rfl,rfl⟩ := owner
  exact (h.path.reuse a' lt slot).1

theorem Ended.inOrder (e f : Ended v) (owner : e.issue.owner = f.issue.owner)
    (lt : e.issue.j < f.issue.j) : e.last ≤ f.last := by
  rcases e with ⟨⟨d,r,⟨⟨c,j⟩,s,q,t,b⟩,m,l,a⟩,time,⟨n,h⟩⟩
  rcases f with ⟨⟨d',r',⟨⟨c',j'⟩,s',q',t',b'⟩,m',l',a'⟩,time',⟨n',h'⟩⟩
  simp only [Issue.owner,Prod.mk.injEq] at owner
  obtain ⟨rfl,rfl,rfl⟩ := owner
  exact Nat.le_of_lt_succ (crosses (takenMono _ _ _) h.path.finish
    (Nat.lt_trans lt h'.path.finish.2))

def Ended.dest (e : Ended v) : D × R × Nat :=
  (e.issue.d,e.issue.r,e.issue.item.row B e.issue.d e.issue.r)

theorem Ended.dense (e f : Ended v) (eq : e.dest = f.dest) : e = f := by
  apply Ended.key
  rcases e with ⟨⟨d,r,i,m,l,a⟩,time,⟨n,h⟩⟩
  rcases f with ⟨⟨d',r',i',m',l',a'⟩,time',⟨n',h'⟩⟩
  simp only [Ended.dest,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,row⟩ := eq
  have same : i = i' := h.observed.byRow h'.observed row
  subst i'
  rfl

#assert_proof_axioms actualCopy
#assert_proof_axioms Issue.key
#assert_proof_axioms Issue.before
#assert_proof_axioms Issue.atEnd
#assert_proof_axioms Issue.recycle
#assert_proof_axioms Ended.byTime
#assert_proof_axioms Ended.reuse
#assert_proof_axioms Ended.inOrder
#assert_proof_axioms Ended.dense
end W2.Stream
