import BWrap

/-! Consume A's demand predicate at actual B event times, with no claim
of a physical read or a full ForwardCredit.State simulation. -/
namespace Q1.Progress.Native
open ForwardCredit (Key Use Need)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z : Nat}

def Occurs (u : Run a) (d : D) (r : R) (s : S) (b q : Nat) : Use → Prop
  | .metadata => Inspects u d r s b q
  | .copy => Copies u d r s b q
  | .wait => Waits u d r s b q

theorem Sequence.needed (key : Key)
    (seq : Sequence u key.domain key.source r q j p l i k h) (op : Use)
    (need : Need ((spec a key).column key.source) r q op) :
    ∃ b, l < b ∧ b < h ∧ Occurs u key.domain r key.source b q op := by
  obtain ⟨_,li,ik,kh,_⟩ := seq.clocks
  have path (hit : (a.cfg key.domain r).routed key.source q = true) :
      ∃ b, i < b ∧ b < k ∧ Copies u key.domain r key.source b q ∧ Waits u key.domain r key.source k q := by
    rcases seq.route with ⟨off,_⟩ | ⟨_,ok⟩
    · exact (Bool.false_ne_true (off.symm.trans hit)).elim
    · exact ok
  cases op with
  | metadata => exact ⟨i,li,by omega,seq.inspect⟩
  | copy =>
    obtain ⟨b,ib,bk,copy,_⟩ := path need
    exact ⟨b,by omega,by omega,copy⟩
  | wait =>
    obtain ⟨_,_,_,_,wait⟩ := path need
    exact ⟨k,by omega,kh,wait⟩

/-- All old generations and all readers refer to a common covering issue
and *one* warp read. A value strictly below that payment is permitted. -/
structure Reuse (u : Run a) (key : Key) (t n j i h v m : Nat) : Prop where
  actual : Witness u key.domain key.source t n j i h v m
  each : ∀ q, q < a.ticket key.domain key.source t → q%4 = a.ticket key.domain key.source t%4 →
    q/4 < a.ticket key.domain key.source t/4 ∧
    q < cache u key.domain key.source t (n+1) ∧ q < m ∧
    ∀ r, ∃ p l b e z, Sequence u key.domain key.source r q j p l b e z ∧
      ∀ op, Need ((spec a key).column key.source) r q op →
        ∃ f, l < f ∧ f < z ∧ Occurs u key.domain r key.source f q op

theorem reuse (u : Run a) (cold : u.state 0 = World.initial a) (key : Key)
    (pack : Packed (u.state n) (u.state (n+1)) key.source t)
    (hit : t ∈ a.tokens key.domain key.source) (many : 4 ≤ a.ticket key.domain key.source t) :
    ∃ j i h v m, Reuse u key t n j i h v m := by
  have room : a.ticket key.domain key.source t < cache u key.domain key.source t (n+1) + 4 :=
    ((frame (u.reached n) (u.step n)).packSite pack).2 key.domain hit |>.1
  obtain ⟨j,i,h,v,m,w⟩ := witness cold pack hit (by omega)
  refine ⟨j,i,h,v,m,w,?_⟩
  intro q lt slot
  obtain ⟨generation,prev,less,all⟩ := w.allReaders cold q lt slot
  refine ⟨generation,prev,less,?_⟩
  intro r
  obtain ⟨p,l,b,e,z,seq⟩ := all r
  exact ⟨p,l,b,e,z,seq,Sequence.needed key seq⟩

theorem recordedMasks (c : D) :
    ((Routed.recorded.slice c).cfg 0 7).routed 0 0 = true ∧
    ((Routed.recorded.slice c).cfg 0 0).routed 0 0 = false := by
  rcases two c with eq|eq <;> subst c <;> decide +kernel

theorem bothRoutes (v : Pair.Trace Routed.recorded) (cold : v.state 0 = Pair.initial Routed.recorded)
    (done : v.Finished z) (c : D) :
    let u := v.channel c
    ∃ t n j i h w m, n < z ∧ (Routed.recorded.slice c).ticket 0 0 t = 4 ∧
      Witness u 0 0 t n j i h w m ∧
      (∃ p l b e y f, Sequence u 0 0 7 0 j p l b e y ∧ b < f ∧ f < e ∧
        Copies u 0 7 0 f 0 ∧ Waits u 0 7 0 e 0) ∧
      (∃ p l b e y, Sequence u 0 0 0 0 j p l b e y ∧ Skips u 0 0 0 e 0) := by
  obtain ⟨t,_,eq,n,j,i,h,w,m,less,proof⟩ := nonempty v cold done c 0 0
  have readers := (proof.allReaders (coldChannel v cold c) 0
    (by rw [eq]; decide) (by rw [eq])).2.2.2
  obtain ⟨p,l,b,e,y,hit⟩ := readers 7
  obtain ⟨p',l',b',e',y',miss⟩ := readers 0
  have take := hit.route
  have skip := miss.route
  unfold Route at take skip
  rw [(recordedMasks c).1] at take
  rw [(recordedMasks c).2] at skip
  obtain ⟨_,f,copy⟩ := take.resolve_left (fun off => Bool.false_ne_true off.1.symm)
  exact ⟨t,n,j,i,h,w,m,less,eq,proof,⟨p,l,b,e,y,f,hit,copy⟩,
    ⟨p',l',b',e',y',miss,(skip.resolve_right (fun on => Bool.false_ne_true on.1)).2.2⟩⟩

#assert_proof_axioms Sequence.needed
#assert_proof_axioms reuse
#assert_proof_axioms recordedMasks
#assert_proof_axioms bothRoutes
end Q1.Progress.Native
