import EVFirstReturn

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open WireBridge
open Extra.Fifo (Cross)
open WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 670000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable {c : D} {q cut land send close report pack issue applyAt read request amount : Nat}
    {x y : Checks p}
local notation "rule" => Join.guarded u h.cold p m
local notation "orig" => Join.witness z p
local notation "mx0" => _root_.W2.Mask.execution
local notation "mp0" => _root_.W2.Mask.program

open Extra.Fifo (At applied)
local notation "grant0" => appliedPrefix v c d s (cut+1)
local notation "act" => v.channel c

/-- The first applied prefix to cover q. Its scan and amount belong to
this trace. The same scan follows every reader's actual report, even
a skipped row. -/
structure Refund (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d c : D) (s : S) (q cut issue : Nat) : Prop where
  sent : At (Extra.Fifo.issued (v.channel c) d s) issue (appliedPrefix v c d s (cut+1))
  receive : At (applied (v.channel c) d s) cut (appliedPrefix v c d s (cut+1))
  steps : issue < cut ∧ cut < m ∧ (v.channel c).site issue = .scan d ∧
    (v.channel c).site cut = .apply d s
  only : ∀ j, At (Extra.Fifo.issued (v.channel c) d s) j (appliedPrefix v c d s (cut+1)) → j = issue
  pending : ∀ k, appliedPrefix v c d s (cut+1) ∈ (cutAt v k).grants c d s ↔ issue < k ∧ k ≤ cut
  all : ∀ r, ∀ x : Checks p, ∀ t send land i close report,
    CheckRecord z p (Join.guarded u h.cold p m) (Join.witness z p) H Y x d c s r q t send land i close report →
    report < issue ∧ publish z p H (.inr x) (giveAt c d s cut) ∧
    ∀ k, (mp0 (WireBridge.code z p H) (slice z p k)).programOrder (.inl (.inr x))
      (.inr (giveAt c d s cut)) ↔ cut < k

theorem refund (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (end0 : ReturnAt v m c d s q cut) (before : cut < m) :
    ∃ issue, Refund z p H Y d c s q cut issue := by
  have cross := end0.boundary before
  have rise : At (applied (act) d s) cut grant0 := ⟨Nat.lt_of_le_of_lt cross.1 cross.2,rfl⟩
  obtain ⟨recv,j,lt,send0,site,only,tickets⟩ := Extra.Fifo.order (act) d s
    (Native.coldChannel v h.cold c) rise
  have wr : Pulse.Writes v m (giveAt c d s cut) :=
    Pulse.signal_iff.mpr ⟨before,rise.1⟩
  refine ⟨j,send0,rise,⟨lt,before,site,recv⟩,only,Transit.grantAt h.cold send0 rise,?_⟩
  intro lane a tok e l inspect0 finish0 store rec0
  obtain ⟨j0,low,_,_,only0,_⟩ := (tickets q cross.2 lane).found
  have prior : store < j := (only0 store rec0.actual.path.done).symm ▸ low
  obtain ⟨_,window⟩ := maskTransit g.actual fixed0 g.binds g.run rec0
  have first : inspect0 < cut+1 := by
    obtain ⟨_,_,i0,j1,_⟩ := rec0.actual.path.clocks
    omega
  have pub : publish z p H (.inr a) (giveAt c d s cut) :=
    ⟨wr,(window.inspected _).mpr first,.grant rec0.key cross.2⟩
  refine ⟨prior,pub,?_⟩
  intro k
  exact ⟨fun path => path.2.1.1,fun hi =>
    ⟨(window.inspected k).mpr (Nat.lt_of_lt_of_le first hi),⟨hi,.inl wr⟩,pub⟩⟩

#assert_proof_axioms refund
#print axioms refund
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
