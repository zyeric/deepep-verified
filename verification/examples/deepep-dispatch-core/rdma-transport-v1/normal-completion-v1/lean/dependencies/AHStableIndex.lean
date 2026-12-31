import AHStableVotes

/-! The trace agrees only through the installation. All later behavior
is arbitrary and may include nonendpoints, stalled or failed attempts.
Only the B step relation and that prefix are used below. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

variable {v' : Run a} {h h' : NativeVote.Index}
  {amount poll write charge claim saved token : Nat} {f1 f2 : Nat → Nat}
  {e : N9.ForwarderBatch.Event}

namespace NativeVote

theorem Receipt.order (x : Receipt u d s i j h) :
    h.issue < h.apply ∧ h.apply < h.read ∧ h.read ≤ h.pack ∧ h.pack < h.lock ∧ h.lock < i :=
  ⟨x.prior,x.covers.prior,x.byPack,x.before,x.after⟩

theorem Receipt.compare (x : Receipt u d s i j h) (y : Receipt v' d s i j h')
    (same : Same u v' n) (lt : i < n) : h = h' := by
  obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := x.order
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := y.order
  have token : h.token = h'.token := (Site.mark.inj
    (x.mark.symm.trans ((same.site lt).trans y.mark))).2.1
  have start : h.pack = h'.pack := by
    apply packedOnce (u := v') _ y.pack
    rw [Pack,←token,←same.state (i := h.pack) (by omega),
      ←same.state (i := h.pack+1) (by omega)]
    exact x.pack
  have lock : h.lock = h'.lock := by
    rcases Nat.lt_trichotomy h.lock h'.lock with first|equiv|second
    · have held := x.locked _ first (Nat.le_of_lt e₅)
      rw [Hold,same.state (i := h'.lock) (by omega),y.free] at held; contradiction
    · exact equiv
    have held := y.locked _ second (Nat.le_of_lt c₅)
    rw [Hold,←same.state (i := h.lock) (by omega),x.free] at held; contradiction
  have warp : h.warp = h'.warp := congrArg Input.warp token
  have time : h.read = h'.read := by
    rcases Nat.lt_trichotomy h.read h'.read with first|equiv|second
    · apply (x.last h'.read first (by omega) _).elim
      rw [warp]
      exact same.symm.request (by omega) y.sampled.1
    · exact equiv
    apply (y.last h.read second (by omega) _).elim
    rw [←warp]
    exact same.request (by omega) x.sampled.1
  have seen : h.sample = h'.sample := by
    have claim := x.sampled.2.2.1
    rw [same.values (i := h.read) (by omega),time] at claim
    exact claim.symm.trans y.sampled.2.2.1
  have now : Covers (applied v' d s) h.sample h.read h.apply h.amount := by
    apply x.covers.transfer _ y.covers.increasing
    intro k le
    rw [applied,applied,same.state (i := k) (by omega)]
  rw [time,seen] at now
  obtain ⟨app,money⟩ := y.covers.only now
  have raised := same.raised (by omega) x.issue
  rw [money] at raised
  have issuedAt := y.unique _ raised
  cases h; cases h'
  simp only [Index.mk.injEq]
  exact ⟨token,start,lock,issuedAt,app,time,seen,money⟩

theorem Receipt.transfer (x : Receipt u d s i j h)
    (init : u.state 0 = World.initial a) (same : Same u v' n) (lt : i < n) :
    Receipt v' d s i j h := by
  have mark := same.mark lt x.install.fresh
  obtain ⟨_,real⟩ := receipt (same.1.symm.trans init) mark x.wrap
  rw [x.compare real same lt]
  exact real

theorem Receipt.fixed (x : Receipt u d s i j h)
    (init : u.state 0 = World.initial a) (same : Same u v' n) (lt : i < n) :
    Receipt v' d s i j h ∧ (∀ k z, Receipt v' d s k j z → k = i ∧ z = h) ∧
      ∀ r p w b, Row u d s r h.issue h.amount p w b →
        Row v' d s r h.issue h.amount p w b ∧
          ∀ f g y, Row v' d s r h.issue h.amount f g y → f = p ∧ g = w ∧ y = b := by
  have paid := x.transfer init same lt
  refine ⟨paid,fun _ _ other => other.only paid,?_⟩
  intro r p w b row
  obtain ⟨_,_,_,_,_⟩ := x.order
  have vote := row.transfer init same (by omega)
  exact ⟨vote,fun _ _ _ => vote.unique⟩

#assert_proof_axioms Receipt.compare
#assert_proof_axioms Receipt.transfer
#assert_proof_axioms Receipt.fixed
end NativeVote
end Q1.Progress.CreditBridge.Lift
