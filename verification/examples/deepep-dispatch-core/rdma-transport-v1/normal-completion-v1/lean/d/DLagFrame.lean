import DNegativeEndpoint

/-! Isolate the DLagFrame step of the lag example (D/negative leaf). -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem fields {x y : World} (tx : x.tx = y.tx) (wire : x.wire = y.wire)
    (endp : x.endp = y.endp) (scan : x.scan = y.scan) : x = y := by
  cases x
  cases y
  simp_all

def Frame (x y : World) :=
  x.tx = y.tx ∧ x.wire = y.wire ∧ x.scan = y.scan ∧
    ∀ d r, ¬((0 : D) = d ∧ (0 : R) = r) → x.endp d r = y.endp d r

theorem between {x y p q : World} (a : Frame p x) (b : Frame x y) (c : Frame q y) :
    Frame p q :=
  ⟨a.1.trans (b.1.trans c.1.symm),a.2.1.trans (b.2.1.trans c.2.1.symm),
    a.2.2.1.trans (b.2.2.1.trans c.2.2.1.symm),
    fun d r h => (a.2.2.2 d r h).trans ((b.2.2.2 d r h).trans (c.2.2.2 d r h).symm)⟩

def LocalOp (k : Site) :=
  k = .idle ∨ k = .run 0 0 ∨ k = .waitCopy 0 0 ∨ k = .receive 0 0 ∨ k = .finishRead 0 0

theorem localStep {k : Site} (h : LocalOp k) (x : World) (a : Input) (w : Values) :
    Frame (x.advance a k w) x := by
  have tx (s) : k.tx w s = .rest := by rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  have wire (d s) : k.wire w d s = .rest := by rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  have scan (d) : k ≠ .scan d := by
    rcases h with rfl|rfl|rfl|rfl|rfl <;> intro bad <;> cases bad
  have port (d r) (miss : ¬((0 : D) = d ∧ (0 : R) = r)) : k.port w d r = .rest := by
    rcases h with rfl|rfl|rfl|rfl|rfl
    · rfl
    all_goals rw [Site.port,ite_eq_right miss]
  refine ⟨?_,?_,?_,?_⟩
  · funext s
    simp only [World.advance,tx,Tx.attempt]
  · funext d s
    simp [World.advance,wire,scan,Wire.attempt,Wire.credit]
  · funext d
    simp [World.advance,scan]
  · intro d r miss
    simp only [World.advance,port d r miss,Endpoint.tick]

theorem deliver {x y : World} (h : Frame x y) (a : Input) (u v : Values) :
    Frame (x.advance a (.deliver 0 1) u) (y.advance a (.deliver 0 1) v) := by
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
  funext d s
  simp [World.advance,Site.wire,World.ready,h.1,h.2.1,h.2.2.1]

def IntervalStep (v w : Pair.Trace launch) (i : Nat) :=
  (((v.channel 0).site i = .deliver 0 1 ∧ (w.channel 0).site i = .deliver 0 1) ∨
    (LocalOp ((v.channel 0).site i) ∧ LocalOp ((w.channel 0).site i))) ∧
    (v.offer i).channel ≠ 1 ∧ (w.offer i).channel ≠ 1

instance (v w i) : Decidable (IntervalStep v w i) := by
  unfold IntervalStep LocalOp
  infer_instance

theorem pushed {v w : Pair.Trace launch} {k : Nat} (state : v.state k = w.state k)
    (pick : v.offer k = w.offer k) : v.state (k+1) = w.state (k+1) := by
  have h := v.step k
  rw [state,pick] at h
  exact Option.some.inj (h.symm.trans (w.step k))

theorem before (v w : Pair.Trace launch) (start : v.state 0 = w.state 0)
    (picks : ∀ j, j < 18 → v.offer j = w.offer j) (i : Nat) (hi : i ≤ 18) :
    v.state i = w.state i := by
  induction i with
  | zero => exact start
  | succ k ih => exact pushed (ih (by omega)) (picks k (by omega))

theorem outside (v w : Pair.Trace launch) (start : v.state 18 = w.state 18)
    (work : ∀ i, 18 ≤ i → i < 32 → IntervalStep v w i)
    (i : Nat) (lo : 18 ≤ i) (hi : i ≤ 32) :
    Frame (v.state i 0) (w.state i 0) ∧ v.state i 1 = w.state i 1 := by
  induction lo with
  | refl =>
    rw [start]
    exact ⟨⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩,rfl⟩
  | @step j low ih =>
    have lower : 18 ≤ j := low
    obtain ⟨h,same⟩ := ih (by omega)
    obtain ⟨ops,l,r⟩ := work j lower (by omega)
    refine ⟨?_,(Pair.isolated (v.step j) 1 l).trans
      (same.trans (Pair.isolated (w.step j) 1 r).symm)⟩
    change Frame ((v.channel 0).state (j+1)) ((w.channel 0).state (j+1))
    rw [(v.channel 0).next,(w.channel 0).next]
    rcases ops with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
      exact deliver h _ _ _
    · exact between (localStep a _ _ _) h (localStep b _ _ _)

theorem glue (x y : Pair.State) (outer : Frame (x 0) (y 0) ∧ x 1 = y 1)
    (inner : (x 0).endp 0 0 = (y 0).endp 0 0) : x = y := by
  obtain ⟨⟨tx,wire,scan,rest⟩,off⟩ := outer
  funext c
  rcases two c with rfl | rfl
  · refine fields tx wire ?_ scan
    funext d r
    by_cases hit : (0 : D) = d ∧ (0 : R) = r
    · obtain ⟨rfl,rfl⟩ := hit
      exact inner
    · exact rest d r hit
  · exact off

#assert_proof_axioms localStep
#print axioms localStep
#assert_proof_axioms deliver
#print axioms deliver
#assert_proof_axioms before
#print axioms before
#assert_proof_axioms outside
#print axioms outside
#assert_proof_axioms glue
#print axioms glue
end Q1.Progress.Output.DispatchNegative.Lag
