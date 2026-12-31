import LastWindow
import SubmitExamples
import ControlOrder

/-! Clients on the original global clock and the original attempts. -/
namespace Q1.Progress.Extra

theorem noRead {a : Input} {x : World} (ok : x.Sound a) (done : Complete a (x.cut a))
    (l : L) (k : Site) : x.asks a l k = none := by
  cases k with
  | start s t =>
    have joined : (x.tx s).joined a s = true := done.joined s
    simp only [World.asks]
    split
    · rename_i h
      have all := of_decide_eq_true joined t (List.mem_range.mpr ((a.mem _ _ _).mp h.2.1).1)
      exact (Bool.false_ne_true (h.2.2.1.symm.trans all.1)).elim
    · rfl
  | submit d s =>
    have eq : (x.wire d s).sent = a.total d s := (done.links d s).2.1
    simp [World.asks,eq]
  | run d r =>
    have ended := (N9.ForwarderBatch.reached_invariant (ok.endp d r).reached).retired.mp
      (done.retired d r)
    simp [World.asks,ended]
  | receive d r =>
    have eq : (x.ports d r).done = a.rows d r := (done.windows d r).2.1
    simp [World.asks,eq]
  | scan d =>
    have exit : (x.scan d).exited = true := done.exited d
    simp [World.asks,exit]
  | _ => rfl

/-- Strict weakening for the read contract alone does not enlarge the
class of fair runs. After termination there is no actual read left. -/
theorem readBridge {a : Input} (u : Run a) (workers : u.Workers)
    (transport : u.FairKind .transport) (copies : u.FairKind .copy) :
    Sufficient u ↔ u.Visible := by
  refine ⟨?_,weaker⟩
  intro read w l _
  obtain ⟨n,settled⟩ := weakerFinish workers read transport copies
  refine ⟨n,fun i hi actual => ?_⟩
  rw [noRead (u.sound i) (settled i hi)] at actual
  contradiction

variable {a : Launch} (u : Pair.Trace a)

theorem weakerPairFinish (init : u.state 0 = Pair.initial a)
    (workers : ∀ c, (u.channel c).Workers)
    (read : ∀ c, Sufficient (u.channel c))
    (transport : ∀ c, (u.channel c).FairKind .transport)
    (copies : ∀ c, (u.channel c).FairKind .copy) : ∃ n, u.Finished n :=
  u.actualFinish init fun c =>
    ⟨(workers c).scheduled,(readBridge _ (workers c) (transport c) (copies c)).mp (read c),
      transport c,copies c⟩

open Fifo

theorem selected {c : D} {k : Site} {i : Nat} (hit : (u.channel c).site i = k)
    (proper : k ≠ .idle) : (u.offer i).channel = c ∧ (u.offer i).offer.site = k := by
  change ((u.offer i).atChannel c).site = _ at hit
  by_cases right : (u.offer i).channel = c
  · exact ⟨right,by simpa only [Choice.atChannel,right,ite_true] using hit⟩
  · simp [Choice.atChannel,right,fresh] at hit
    exact (proper hit.symm).elim

structure Payment (c d : D) (s : S) (n t : Nat) : Prop where
  located : ∃ i j m, j < i ∧ i < n ∧ t < m ∧
    Cross (applied (u.channel c) d s) i t ∧ At (applied (u.channel c) d s) i m ∧
    (u.offer i).channel = c ∧ (u.offer i).offer.site = .apply d s ∧
    At (issued (u.channel c) d s) j m ∧
    (u.offer j).channel = c ∧ (u.offer j).offer.site = .scan d ∧
    (∀ h, At (issued (u.channel c) d s) h m → h = j) ∧
    ∀ v, v < m → ∀ r, Ticket (u.channel c) d s r j v

theorem pastWindow (init : u.state 0 = Pair.initial a) {n} (endAt : u.Finished n)
    (c d s t) (large : t + 4 < (a.slice c).total d s) :
    Payment u c d s n t := by
  let v := u.channel c
  have start : v.state 0 = World.initial (a.slice c) := congrFun init c
  have full : (a.slice c).total d s ≤ applied v d s n + 4 :=
    ((endAt.complete c).links d s).2.2.2.2
  have base : applied v d s 0 = 0 := by simp only [applied,start]; rfl
  obtain ⟨i,early,cross⟩ := find base (show t < applied v d s n by omega)
  have hit : At (applied v d s) i (applied v d s (i+1)) :=
    ⟨Nat.lt_of_le_of_lt cross.1 cross.2,rfl⟩
  obtain ⟨act,j,lt,issue,scan,only,tickets⟩ := Fifo.order v d s start hit
  have eh := selected u (c := c) act (by intro h; cases h)
  have sh := selected u (c := c) scan (by intro h; cases h)
  exact ⟨i,j,_,lt,early,cross.2,cross,hit,eh.1,eh.2,issue,sh.1,sh.2,only,tickets⟩

/-- Both directions conserve the chronological list of endpoints at
completion. The last reverse endpoint may be smaller than the total. -/
theorem exactHistory (init : u.state 0 = Pair.initial a) {n} (done : u.Finished n)
    (c d s) :
    history (submitted (u.channel c) d s) n = history (landed (u.channel c) d s) n ∧
    history (issued (u.channel c) d s) n = history (applied (u.channel c) d s) n := by
  have start : (u.channel c).state 0 = World.initial (a.slice c) := congrFun init c
  have data : (((u.channel c).state n).wire d s).data = [] := (done.drained c d s).1
  have grants : (((u.channel c).state n).wire d s).grants = [] := (done.drained c d s).2.1
  have h := Fifo.all (u.channel c) d s n
  rw [start,data,grants] at h
  simpa only [World.initial,List.nil_append,List.append_nil] using h

theorem routedPayments :
    let v := Pair.client Routed.recorded
    ∃ n, v.Finished n ∧ ∀ c d s, Payment v c d s n 0 ∧
      ∀ t, t + 4 < Routed.bySource c d s → Payment v c d s n t := by
  let v := Pair.client Routed.recorded
  obtain ⟨n,done⟩ := Routed.launched.2
  refine ⟨n,done,fun c d s => ?_⟩
  obtain ⟨eq,gt⟩ := Routed.demands c d s
  exact ⟨pastWindow v rfl done c d s 0 gt,
    fun t lt => pastWindow v rfl done c d s t (by rw [eq]; exact lt)⟩

#assert_proof_axioms noRead
#assert_proof_axioms readBridge
#assert_proof_axioms weakerPairFinish
#assert_proof_axioms selected
#assert_proof_axioms pastWindow
#assert_proof_axioms exactHistory
#assert_proof_axioms routedPayments
#check noBound
#check zero_iff
#check sharp
#check Submit.strict
#check readBridge
#check weakerPairFinish
#check Fifo.all
#check Fifo.order
#check pastWindow
#check exactHistory
#check routedPayments
#print axioms routedPayments
#print axioms weakerPairFinish
#print axioms sharp
end Q1.Progress.Extra
