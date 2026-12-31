import O1Capture

/-! A partially instantiated Chain.Channel. The two array projections,
their ordering, and the grant guard are proved from this run for *any*
walk parameter. No Chain.Valid claim about a placeholder walk follows. -/
namespace Q1.Progress.Output.Port
open CommVerify.DeepEP.Normal
open Native.Joint (End)
open Extra.Fifo (At)
variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S} {r : R} {n i j : Nat}

/-- Real issues, with the pre-transition index as the common logical cut. -/
def grants (v : Pair.Trace B) (c d : D) (s : S) (n : Nat) : List Chain.Channel.Grant :=
  let h := Extra.Fifo.issued (v.channel c) d s
  (List.range n).filterMap fun k => if h k < h (k+1) then some (h (k+1),k) else none

theorem grantAt :
    (j,i) ∈ grants v c d s n ↔ i < n ∧ At (Extra.Fifo.issued (v.channel c) d s) i j := by
  simp only [grants,List.mem_filterMap,List.mem_range,At]
  constructor
  · rintro ⟨k,lt,eq⟩
    split at eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨lt,by assumption,rfl⟩
    · contradiction
  · rintro ⟨lt,step,eq⟩
    exact ⟨i,lt,by rw [ite_eq_left step,eq]⟩

abbrev Index (B : Launch) (c d : D) (s : S) := Fin (Bridge.packets B d c s).length

theorem count (B : Launch) (c d : D) (s : S) :
    (Bridge.packets B d c s).length = (B.slice c).total d s := by
  simp [Bridge.packets,Input.total]

abbrev Sheet (v : Pair.Trace B) (c d : D) (n : Nat) :=
  ∀ s, ∀ q : Index B c d s, Packet v c d s n q.val

noncomputable def sheet (cold : v.state 0 = Pair.initial B) (done : End v n) (c d) :
    Sheet v c d n := fun s q =>
  Classical.choice (capture cold done (Nat.lt_of_lt_of_eq q.isLt (count B c d s)))

variable (w : Sheet v c d n) (walk : R → Chain.Walk)

def channel : Chain.Channel where
  p := Bridge.packets B d c
  capacity := 4
  chunk := 2
  send s := List.ofFn (fun q => (w s q).tx)
  line r := ⟨walk r,fun s => List.ofFn (fun q => (w s q).rx r)⟩

theorem outAt (q : Index B c d s) :
    (channel w walk).tx s q.val = (w s q).tx := by
  simp [Chain.Channel.tx,channel,q.isLt]

theorem visitAt (q : Index B c d s) (r) :
    (channel w walk).rx r s q.val = (w s q).rx r := by
  simp [Chain.Channel.rx,channel,q.isLt]

theorem forward (s) : (channel w walk).forward s := by
  refine ⟨by simp [channel,Chain.Channel.n],?_,fun r => ⟨by simp [channel,Chain.Channel.n],?_⟩⟩
  · intro i
    let x := w s i
    have order := x.times 0
    rw [outAt w walk i]
    refine ⟨show x.pack < x.land by omega,?_⟩
    intro lt
    let k : Index B c d s := ⟨i.val+1,lt⟩
    rw [outAt w walk k]
    exact x.monotone (w s k) (Nat.le_succ _)
  · intro i
    let x := w s i
    unfold Chain.Channel.bound
    rw [visitAt w walk i]
    have hi := Nat.le_trans (x.upper r).2.1 (x.upper r).2.2
    rw [← count] at hi
    have lo := (x.upper r).1
    let k : Index B c d s := ⟨(x.rx r).upper-1,by omega⟩
    change i.val < (x.rx r).upper ∧ (x.rx r).upper ≤ (Bridge.packets B d c s).length ∧
      ((channel w walk).tx s k.val).posted < (x.rx r).inspect ∧ (x.rx r).inspect < (x.rx r).report
    rw [outAt w walk k]
    have order := x.times r
    exact ⟨lo,hi,x.afterOffer r (w s k) (show (x.rx r).upper-1 < (x.rx r).upper by omega),
      show (x.reader r).inspect < (x.reader r).report by omega⟩

theorem copied (cold : v.state 0 = Pair.initial B) (backed : Native.Backed (v.channel c) n)
    (s) : (channel w walk).copied s (grants v c d s n) := by
  intro i
  dsimp only
  rw [outAt w walk i]
  let x := w s i
  refine ⟨x.window.1,x.window.2,?_⟩
  rcases Nat.eq_zero_or_pos x.tx.head with zero|pos
  · exact .inl zero
  obtain ⟨issue,applyAt,sample,request,amount,bill⟩ :=
    Native.witness (Native.coldChannel v cold c) x.history.install.pack x.history.identity.hit pos
  have order := x.times 0
  have lt : x.pack < n := by omega
  have before := bill.cover.before
  have clk := bill.clocks
  exact .inr ⟨(amount,issue),grantAt.mpr ⟨by omega,bill.cover.issue⟩,
    bill.exact backed lt,show issue < x.pack by omega⟩

theorem reportBound (cold : v.state 0 = Pair.initial B) (s) :
    ∀ g ∈ grants v c d s n, ∀ r, ∀ i : (channel w walk).T s, i.val < g.1 →
      ((channel w walk).rx r s i).report < g.2 := by
  rintro ⟨amount,issue⟩ mem r i lt
  rw [visitAt w walk i]
  have ticket := Extra.Fifo.ticket (v.channel c) d s r (Native.coldChannel v cold c)
    (grantAt.mp mem).2 lt
  obtain ⟨p,l,b,e,z,path⟩ := Native.ordered (Native.coldChannel v cold c) ticket
  have eq := path.uniqueStore _ ((w s i).reader r).actual.path.done
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) path.clocks.2.2.2.2

#assert_proof_axioms forward
#assert_proof_axioms copied
#assert_proof_axioms reportBound
#print axioms forward
#print axioms copied
#print axioms reportBound
end Q1.Progress.Output.Port
