import BJoint

/-! Join A's actual ballots to the unique report crossing and ordered use
on B's clock. One witness supplies both ends of the vote interval. -/
namespace Q1.Progress.Native.Joint
open Extra.Fifo (applied issued)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z b e : Nat}

structure Ballot (u : Run a) (d : D) (s : S) (r : R) (q m j p l b e z k : Nat) : Prop where
  path : Sequence u d s r q j p l b e z
  decision : z < k ∧ k < j
  vote : CreditBridge.RangeVote u d s r k m
  round : CreditBridge.Since u d k j
  finished : CreditBridge.Finished u d s r q z
  resident : ∀ f, b ≤ f → f ≤ z → CreditBridge.present (u.state f) d s q

theorem ballot (cold : u.state 0 = World.initial a) (aProof : CreditBridge.Support u d s r q j m) :
    ∃ p l b e z k, Ballot u d s r q m j p l b e z k := by
  obtain ⟨p,l,b,e,z,path⟩ := ordered cold aProof.fifo
  obtain ⟨h,k,hk,kj,event,_,done,vote,round⟩ := aProof.witness
  have eq := path.uniqueStore h event
  subst h
  refine ⟨p,l,b,e,z,k,path,⟨hk,kj⟩,vote,round,done,?_⟩
  intro f ge le
  obtain ⟨lo,hi,_⟩ := path.current f ge le
  exact CreditBridge.resident (u.sound f) lo hi

theorem sameRequest {w : W} :
    CreditBridge.Request u d s w h ↔
      ∃ t, w = Input.warp t ∧ Samples a (u.state h) (u.offer h) d s t := by
  constructor
  · rintro ⟨t,site,rfl,wait,hit,blocked⟩
    change t < a.count s ∧ ((u.state h).tx s).packed t = false ∧
      ((u.state h).tx s).prior a s t at wait
    exact ⟨t,rfl,site,hit,wait.2.1,wait.2.2,blocked⟩
  · rintro ⟨t,rfl,sample⟩
    exact ⟨t,sample.site,rfl,⟨((a.mem _ _ _).mp sample.route).1,sample.openToken,sample.prior⟩,
      sample.route,sample.blocked⟩

/-- A's receipt includes the unique application crossing the value minus
one. Its indices identify the same cover as B's FIFO construction. -/
theorem coverOf (cold : u.state 0 = World.initial a) (paid : CreditBridge.Paid u d s q h v) :
    ∃ j i m, i < h ∧ Covering u d s j i m v ∧
      ∀ r, ∃ p l b e z k, Ballot u d s r q m j p l b e z k := by
  obtain ⟨j,i,m,ji,ih,le,cross,app,act,issue,scan,gap,unique,_,each⟩ := paid.receipt
  have pos := paid.positive
  have val : applied u d s i < v := by have := cross.1; omega
  have sample := (issueCause issue).2.2.2.2.1
  have cover : Covering u d s j i m v :=
    ⟨ji,scan,issue,unique,gap,sample,act,app,val,le,fun _ gt r => Extra.Fifo.ticket u d s r cold issue gt⟩
  exact ⟨j,i,m,ih,cover,fun r => ballot cold (each r)⟩

theorem uniqueCover {j' i' m' : Nat} (x : Covering u d s j i m v)
    (y : Covering u d s j' i' m' v) : j = j' ∧ i = i' ∧ m = m' := by
  have cross : Extra.Fifo.Cross (applied u d s) i (v-1) := by
    have lo := x.lower
    have hi := x.upper
    exact ⟨by omega,by rw [x.amount.2]; omega⟩
  have other : Extra.Fifo.Cross (applied u d s) i' (v-1) := by
    have lo := y.lower
    have hi := y.upper
    exact ⟨by omega,by rw [y.amount.2]; omega⟩
  have eq := Extra.Fifo.once (f := applied u d s)
    (fun _ _ le => ((u.grows le).link d s).applied) cross other
  subst i'
  have amt := x.amount.2.symm.trans y.amount.2
  subst m'
  exact ⟨y.unique _ x.issue,rfl,rfl⟩

#assert_proof_axioms ballot
#assert_proof_axioms sameRequest
#assert_proof_axioms coverOf
#assert_proof_axioms uniqueCover
end Q1.Progress.Native.Joint
