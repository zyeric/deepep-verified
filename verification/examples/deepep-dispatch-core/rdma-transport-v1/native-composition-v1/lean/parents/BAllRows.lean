import BRecorded

/-! During final drain a ticket can be consumed and reported without
a later issue. Start from the actual crossing of the report, not a grant. -/
namespace Q1.Progress.Native.Joint
open Extra.Fifo (report landed)
variable {a : Input} {u : Run a} {d : D} {s : S} {r : R}
variable {q N p l i k z t j f : Nat}

theorem reported (cold : u.state 0 = World.initial a) (high : q < report u d s r N) :
    Extra.Fifo.Ticket u d s r N q := by
  have zero : report u d s r 0 = 0 := by rw [report,Run.cut,cold]; rfl
  obtain ⟨z,lt,cross⟩ := Extra.Fifo.find zero high
  obtain ⟨store,_,only⟩ := Extra.Fifo.realStore u d s r cold cross
  have empty : landed u d s 0 = 0 := by rw [landed,cold]; rfl
  have past : q < landed u d s z :=
    Nat.lt_of_lt_of_le cross.2 (Nat.le_trans (storeBound store)
      (Nat.le_trans (chain (u.reached z) d r s).2.2.2.1 (chain (u.reached z) d r s).2.2.2.2.1))
  obtain ⟨l,before,arrival⟩ := Extra.Fifo.find empty past
  have rise : landed u d s l < landed u d s (l+1) := Nat.lt_of_le_of_lt arrival.1 arrival.2
  obtain ⟨atL,p,pl,endpoint,send,unique⟩ := Extra.Fifo.source u d s cold
    (show Extra.Fifo.At (landed u d s) l (landed u d s (l+1)) from ⟨rise,rfl⟩)
  exact ⟨z,lt,cross,store,only,l,before,arrival,atL,
    fun _ another => Extra.Fifo.once (f := landed u d s)
      (fun _ _ le => ((u.grows le).link d s).published) another arrival,p,pl,send,endpoint,unique⟩

structure Readout (u : Run a) (d : D) (s : S) (r : R) (q N p l i k z : Nat) : Prop where
  path : Sequence u d s r q N p l i k z
  complete : CreditBridge.Finished u d s r q z
  resident : ∀ b, i ≤ b → b ≤ z → CreditBridge.present (u.state b) d s q
  protectedUntil : ∀ b, b ≤ z → ∀ q', q < q' → q%4 = q'%4 →
    ¬ ((u.state b).tx s).permit a s d q' ∧ ¬ CreditBridge.Hold u d s b q' ∧
      ¬ CreditBridge.covered (u.state b) d s q' ∧
      ∀ t, t ∈ a.tokens d s → a.ticket d s t = q' → ((u.state b).tx s).packed t = false

theorem readout (cold : u.state 0 = World.initial a) (high : q < report u d s r N) :
    ∃ p l i k z, Readout u d s r q N p l i k z := by
  obtain ⟨p,l,i,k,z,path⟩ := ordered cold (reported cold high)
  have bound := Nat.lt_of_lt_of_le path.done.2 (storeBound path.store)
  refine ⟨p,l,i,k,z,path,(CreditBridge.safe u cold z).complete d s r q bound,?_,?_⟩
  · intro b lo hi
    obtain ⟨small,live,_⟩ := path.current b lo hi
    exact CreditBridge.resident (u.sound b) small live
  · intro b early next old same
    exact exclusive (Nat.le_trans ((u.grows early).link d s).applied
      (path.current z (by have := path.clocks; omega) (Nat.le_refl _)).1) old same

variable {B : Launch} {c : D} {v : Pair.Trace B}

structure Delivered (B : Launch) (c : D) (w : Run (B.slice c)) (d : D) (s : S)
    (q N t j f z p l : Nat) : Prop where
  identity : Token B c d s t q
  install : Installation w d s q t j f z
  before : z < p
  rows : ∀ r, ∃ b e h, Readout w d s r q N p l b e h

theorem End.everyRow (done : End v N) (cold : v.state 0 = Pair.initial B)
    (lt : q < (B.slice c).total d s) :
    ∃ t j f z p l, Delivered B c (v.channel c) d s q N t j f z p l := by
  have init := coldChannel v cold c
  have each (r : R) := readout (u := v.channel c) (d := d) (s := s) (r := r) (q := q) (N := N)
    init (Nat.lt_of_lt_of_eq lt ((done.done.complete c).reports d r s).symm)
  obtain ⟨p,l,i,k,h,row⟩ := each 0
  obtain ⟨t,j,f,z,early,old⟩ := beforeSubmit init row.path
  refine ⟨t,j,f,z,p,l,token old.token old.identity,old,early,?_⟩
  intro r
  obtain ⟨p',l',i',k',h',next⟩ := each r
  obtain ⟨rfl,rfl⟩ := sameTransport row.path next.path
  exact ⟨_,_,_,next⟩

theorem Delivered.unique {w : Run (B.slice c)} (out : Delivered B c w d s q N t j f z p l)
    {N' t' j' f' z' p' l' : Nat} (other : Delivered B c w d s q N' t' j' f' z' p' l') :
    t = t' ∧ j = j' ∧ f = f' ∧ z = z' ∧ p = p' ∧ l = l' := by
  obtain ⟨t0,j0,f0,z0⟩ := out.install.unique other.install
  obtain ⟨_,_,_,left⟩ := out.rows 0
  obtain ⟨_,_,_,right⟩ := other.rows 0
  exact ⟨t0,j0,f0,z0,sameTransport left.path right.path⟩

#assert_proof_axioms reported
#assert_proof_axioms readout
#assert_proof_axioms End.everyRow
#assert_proof_axioms Delivered.unique
end Q1.Progress.Native.Joint
