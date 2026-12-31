import AMPostingClock

/-! Label correspondence on a fixed successful trace. All original
postings have the same sent predicate there. No completion assumption
is needed for uniqueness or for the identity of an existing port. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
open _root_.W2.Stream (Posting Event label uniqueLabel)
open Entrance Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {p q r : Posting v} {i i' : Event p} {j j' : Event q} {k : Event r}

def Rel (p q : Posting v) (i : Event p) (j : Event q) := label p i = label q j

theorem Rel.swap (a : Rel p q i j) : Rel q p j i := Eq.symm a
theorem Rel.comp (a : Rel p q i j) (b : Rel q r j k) : Rel p r i k := Eq.trans a b

theorem Rel.only (a : Rel p q i j) (b : Rel p q i j') : j = j' :=
  uniqueLabel q j j' (a.swap.comp b)

theorem Rel.eq_iff (a : Rel p q i j) (b : Rel p q i' j') : i = i' ↔ j = j' := by
  constructor
  · rintro rfl
    exact a.only b
  rintro rfl
  exact a.swap.only b.swap

theorem total (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (q : Posting v) (i : Event p) : ∃ j : Event q, Rel p q i j := by
  have same := sameSent cold done p q
  rcases q with ⟨sent,t,lo,hi⟩
  change p.sent = sent at same
  subst sent
  exact ⟨i,rfl⟩

theorem reverse (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (p : Posting v) (j : Event q) : ∃ i : Event p, Rel p q i j := by
  obtain ⟨i,pair⟩ := total cold done p j
  exact ⟨i,pair.swap⟩

theorem read (p q : Posting v) (a : Channel.Port v n) : Rel p q (a.rd p) (a.rd q) := by
  rcases a with ⟨d,x,t|f⟩
  · cases t <;> rfl
  rfl

theorem write (p q : Posting v) (a : Channel.Port v n) : Rel p q (a.wr p) (a.wr q) := by
  rcases a with ⟨d,x,t|f⟩
  · cases t <;> rfl
  rfl

theorem Rel.inspection (a : Rel p q i j) (hit : Inspects i) : Inspects j := by
  obtain ⟨d,c,s,l,b,m,ev,rfl⟩ := hit
  have eq : j = checkMask q d c s l b m := uniqueLabel q _ _ a.swap
  exact ⟨d,c,s,l,b,m,ev,eq⟩

theorem Rel.inspects (a : Rel p q i j) : Inspects i ↔ Inspects j :=
  ⟨a.inspection,a.swap.inspection⟩

variable {u : DLayout.SharedInput B}

theorem Rel.toImage (a : Rel p q i j) {s : Source v n u} {e : s.g.E}
    (hit : Channel.Image p s i e) : Channel.Image q s j e := by
  cases hit with
  | rd b =>
    rw [a.only (read p q b)]
    exact .rd b
  | wr b =>
    rw [a.only (write p q b)]
    exact .wr b

theorem Rel.image (a : Rel p q i j) (s : Source v n u) (e : s.g.E) :
    Channel.Image p s i e ↔ Channel.Image q s j e :=
  ⟨a.toImage,a.swap.toImage⟩

theorem Rel.sends (a : Rel p q i j) (b : Rel p q i' j') (s : Source v n u) :
    Sends p s i i' ↔ Sends q s j j' := by
  constructor
  · rintro ⟨e,f,x,y,edge⟩
    exact ⟨e,f,a.toImage x,b.toImage y,edge⟩
  rintro ⟨e,f,x,y,edge⟩
  exact ⟨e,f,a.swap.toImage x,b.swap.toImage y,edge⟩

#assert_proof_axioms Rel.swap
#assert_proof_axioms Rel.comp
#assert_proof_axioms Rel.only
#assert_proof_axioms Rel.eq_iff
#assert_proof_axioms total
#assert_proof_axioms reverse
#assert_proof_axioms read
#assert_proof_axioms write
#assert_proof_axioms Rel.inspects
#assert_proof_axioms Rel.image
#assert_proof_axioms Rel.sends
#print axioms total
#print axioms Rel.image
end Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
