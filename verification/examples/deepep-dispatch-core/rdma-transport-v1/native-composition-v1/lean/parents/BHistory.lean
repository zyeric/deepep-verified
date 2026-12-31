import BReport
import BGrant

/-! Join original-clock row events to grant FIFO crossings. No scan
read-from edge is inferred from the existence of a numerical crossing. -/
namespace Q1.Progress.Native
open Extra.Fifo (submitted landed report applied issued)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v : Nat}

structure Sequence (u : Run a) (d : D) (s : S) (r : R) (q j p l i k h : Nat) : Prop where
  clocks : p < l ∧ l < i ∧ i < k ∧ k < h ∧ h < j
  submit : u.site p = .submit d s
  endpoint : Extra.Fifo.At (submitted u d s) p (landed u d s (l+1))
  uniqueSubmit : ∀ b, Extra.Fifo.At (submitted u d s) b (landed u d s (l+1)) → b = p
  post : u.site l = .deliver d s
  covers : Extra.Fifo.Cross (landed u d s) l q
  uniquePost : ∀ b, Extra.Fifo.Cross (landed u d s) b q → b = l
  inspect : Inspects u d r s i q
  route : Route u d r s i k q
  store : u.Stores d r s h (report u d s r (h+1))
  done : Extra.Fifo.Cross (report u d s r) h q
  uniqueStore : ∀ b, Extra.Fifo.Cross (report u d s r) b q → b = h

theorem ordered (cold : u.state 0 = World.initial a)
    (entry : Extra.Fifo.Ticket u d s r j q) : ∃ p l i k h, Sequence u d s r q j p l i k h := by
  obtain ⟨h,hj,pass,store,uniq,l,_,edge,act,once,p,pl,submit,post,only⟩ := entry.found
  obtain ⟨i,k,kh,seen,path⟩ := doneBefore cold store pass.2
  have il : l < i := by
    by_cases le : i ≤ l
    · have smaller : landed u d s i ≤ landed u d s l := ((u.grows le).link d s).published
      have upper : q < landed u d s i := seen.live.2.1
      exact (Nat.not_lt_of_ge edge.1 (Nat.lt_of_lt_of_le upper smaller)).elim
    · omega
  exact ⟨p,l,i,k,h,⟨pl,il,path.before,kh,hj⟩,submit,post,only,act,edge,once,seen,path,store,pass,uniq⟩

theorem Sequence.current (seq : Sequence u d s r q j p l i k h)
    (b : Nat) (lo : i ≤ b) (hi : b ≤ h) :
    applied u d s b ≤ q ∧ q < landed u d s b ∧ landed u d s b ≤ applied u d s b + 4 := by
  obtain ⟨al,ir,_,_,_,ls,sr,_,room⟩ := chain (u.reached b) d r s
  have upper : report u d s r b ≤ report u d s r h := ((u.grows hi).port d r).report s
  have after : landed u d s i ≤ landed u d s b := ((u.grows lo).link d s).published
  exact ⟨Nat.le_trans al (Nat.le_trans ir (Nat.le_trans upper seq.done.1)),
    Nat.lt_of_lt_of_le seq.inspect.live.2.1 after,Nat.le_trans ls (Nat.le_trans sr room)⟩

def cache (u : Run a) (d : D) (s : S) (t b : Nat) :=
  ((u.state b).tx s).cache d (Input.warp t)

structure Witness (u : Run a) (d : D) (s : S) (t n j i h v m : Nat) : Prop where
  cover : Covering u d s j i m (cache u d s t (n+1))
  clocks : i < h ∧ h ≤ n
  warp : Input.warp t = Input.warp v
  asked : Samples a (u.state h) (u.offer h) d s v
  value : creditRead a (u.state h) (u.offer h) s d = cache u d s t (n+1)
  kept : ∀ b, h < b → b ≤ n+1 → cache u d s t b = cache u d s t (n+1)
  packed : Packed (u.state n) (u.state (n+1)) s t
  ticket : t ∈ a.tokens d s
  room : a.ticket d s t < cache u d s t (n+1) + 4
  priorGrant : m ≤ applied u d s h

theorem witness (cold : u.state 0 = World.initial a)
    (pack : Packed (u.state n) (u.state (n+1)) s t)
    (hit : t ∈ a.tokens d s) (pos : 0 < cache u d s t (n+1)) :
    ∃ j i h v m, Witness u d s t n j i h v m := by
  have f := frame (u.reached n) (u.step n)
  have room := ((f.packSite pack).2 d hit).1
  obtain ⟨h,v,hn,warp,ask,read,keep⟩ := origin u cold (s := s) (d := d) (n := n+1)
    (w := Input.warp t) pos
  have le : cache u d s t (n+1) ≤ applied u d s h := by
    unfold cache
    rw [← read,ask.value]
    exact Nat.min_le_right _ _
  obtain ⟨j,i,m,ih,bill⟩ := covering cold pos le
  have prior : applied u d s (i+1) ≤ applied u d s h := ((u.grows ih).link d s).applied
  rw [bill.amount.2] at prior
  exact ⟨j,i,h,v,m,bill,⟨ih,by omega⟩,warp,ask,read,keep,pack,hit,room,prior⟩

theorem Witness.allReaders (w : Witness u d s t n j i h v m) (cold : u.state 0 = World.initial a)
    (q : Nat) (old : q < a.ticket d s t) (slot : q%4 = a.ticket d s t%4) :
    q / 4 < a.ticket d s t / 4 ∧ q < cache u d s t (n+1) ∧ q < m ∧
    ∀ r, ∃ p l b e z, Sequence u d s r q j p l b e z := by
  have before := old_slot old slot
  have room := w.room
  have bound := w.cover.upper
  have prev : q < m := by omega
  exact ⟨before.2,by omega,prev,fun r => ordered cold (w.cover.tickets q prev r)⟩

#assert_proof_axioms ordered
#assert_proof_axioms Sequence.current
#assert_proof_axioms witness
#assert_proof_axioms Witness.allReaders
end Q1.Progress.Native
