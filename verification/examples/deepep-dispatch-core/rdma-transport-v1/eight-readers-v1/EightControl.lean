import CommVerify.Readers.History
import RdmaControl

namespace N9.Handoff.Cache.Fixed.Rdma.Eight
open CommVerify CommVerify.Readers CommVerify.Readers.History CommVerify.Transport

abbrev Peer := Fin 8
abbrev Tape := List (Action 8)
abbrev Entry := Nat × Nat × Nat

-- Project a single control history onto eight separate access streams.
-- finish is the bound after metadata inspection and any selected payload
-- capture. Its correspondence to those accesses is discharged separately.
structure Group where
  count : Nat
  rows : Peer → List Ticket

def Group.cfg (m : Group) : Config 8 :=
  ⟨m.count, 2, fun r q => (((m.rows r)[q]?).map Ticket.finish).getD 0⟩

def summary (i : Issue 8) : Entry := (i.pre.head,i.post.head,i.sent)

def ledger (s : State 8) := s.issues.reverse.map summary

-- Only relation of issued totals to sender samples, first acknowledgements,
-- and the local (pre-return) ordering. No assumption of safe first return.
def Align (ts : List Ticket) (xs : List Entry) :=
  ∀ q : Fin ts.length, let v := ts[q]
    (q.val < v.head + 4 ∧ v.admit < v.post ∧ v.post < v.acquire ∧ v.acquire < v.finish) ∧
    ((∃ x ∈ xs, q.val < x.2.1 ∧ v.returned = x.2.2) ∨
      ((∀ x ∈ xs, x.2.1 ≤ q.val) ∧ v.finish < v.returned)) ∧
    (∀ x ∈ xs, q.val < x.2.1 → v.returned ≤ x.2.2) ∧
    (v.head = 0 ∨ ∃ x ∈ xs, v.head = x.2.1 ∧ x.2.1 < 2147483648 ∧ x.2.2 < v.admit)

instance (ts : List Ticket) (xs : List Entry) : Decidable (Align ts xs) := by
  unfold Align; infer_instance

variable (m : Group)

def Fits (xs : List Entry) :=
  ∀ r : Peer, (m.rows r).length = m.count ∧ Align (m.rows r) xs

instance (xs : List Entry) : Decidable (Fits m xs) := by unfold Fits; infer_instance

def Accept (tape : Tape) (xs : List Entry) :=
  match CommVerify.replay (tick m.cfg) tape {} with
  | none => false
  | some s => s.cell.stopped && ledger s == xs && decide (Fits m xs)

structure Evidence (xs : List Entry) where
  tape : Tape
  result : State 8
  execution : CommVerify.replay (tick m.cfg) tape {} = some result
  stopped : result.cell.stopped = true
  records : ledger result = xs
  aligned : Fits m xs

variable {m} {xs : List Entry} {tape : Tape}

def build (h : Accept m tape xs = true) : Evidence m xs := by
  unfold Accept at h
  cases eq : CommVerify.replay (tick m.cfg) tape {} with
  | none => simp [eq] at h
  | some t =>
    simp only [eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨tape,t,eq,h.1.1,h.1.2,h.2⟩

namespace Evidence
variable (w : Evidence m xs)

theorem cert {i : Issue 8} (mem : i ∈ w.result.issues) : Certified m.cfg i :=
  (History.valid (by decide : 0 < 2) w.execution).saved i mem

theorem doneAll : ∀ r, w.result.done r = m.count :=
  History.stopped (by decide : 0 < 2) w.execution w.stopped

include w in
theorem before (x : Entry) (mem : x ∈ xs) (r : Peer) (q : Fin (m.rows r).length)
    (inRange : q.val < x.2.1) : (m.rows r)[q].finish < x.2.2 := by
  rw [← w.records] at mem
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
  have t := History.covered (w.cert (List.mem_reverse.mp h)) (by decide : 0 < 2) r inRange
  simpa [summary, Group.cfg, List.getElem?_eq_getElem q.isLt] using t

-- This applies across reader streams. The observer of the admission
-- need not be the slowest reader, or even touch the old payload.
include w in
theorem reuseAll (a r : Peer) (q : Fin (m.rows r).length) (j : Fin (m.rows a).length)
    (older : q.val < j.val) (same : q.val % 4 = j.val % 4) :
    (m.rows r)[q].finish < (m.rows a)[j].admit := by
  obtain ⟨⟨room,_⟩,_,_,sample⟩ := (w.aligned a).2 j
  have covered : q.val < (m.rows a)[j].head := by omega
  rcases sample with zero | ⟨x,mem,eq,_,early⟩
  · omega
  · exact Nat.lt_trans (w.before x mem r q (eq ▸ covered)) early

def grant (key : Transport.Queue) (r : Peer)
    (p : {i // i ∈ w.result.issues}) : Grant (m.rows r) key r where
  done := p.val.done
  pre := p.val.pre
  post := p.val.post
  safe := by rw [(w.aligned r).1]; exact (w.cert p.property).safe
  update := (w.cert p.property).update
  advanced := (w.cert p.property).advances
  -- Logical work identities, not inferred hardware SQ positions.
  amo := ⟨key,p.val.post.head⟩
  route := rfl
  sent := p.val.sent
  flag := p.val.sent
  causal := Nat.le_refl _
  finished := by
    intro q bound
    have t := (w.cert p.property).earlier r _ bound
    simpa [Group.cfg,List.getElem?_eq_getElem q.isLt] using t

def grants (key : Transport.Queue) (r : Peer) :=
  (w.result.issues.attach.reverse.map (w.grant key r))

theorem reflect (key : Transport.Queue) (r : Peer) :
    (w.grants key r).map (fun g => (g.pre.head, g.post.head, g.sent)) = xs := by
  refine Eq.trans ?_ w.records
  unfold grants ledger
  rw [List.map_map, List.map_reverse, List.map_reverse]
  change (w.result.issues.attach.map (fun i => summary i.val)).reverse = _
  simp

def control (key : Transport.Queue) (r : Peer) : Control (m.rows r) key r where
  grants := w.grants key r
  localOrder q := ((w.aligned r).2 q).1
  boundary := by
    intro q
    have h := ((w.aligned r).2 q).2.1
    rw [← w.reflect key r] at h
    rcases h with ⟨x,mem,lt,eq⟩ | terminal
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      exact .inl ⟨a,ha,lt,eq⟩
    · exact .inr ⟨fun a ha => terminal.1 _ (List.mem_map_of_mem ha), terminal.2⟩
  first := by
    intro g mem q lt
    exact ((w.aligned r).2 q).2.2.1 _
      (by rw [← w.reflect key r]; exact List.mem_map_of_mem mem) lt
  sample := by
    intro j
    rcases ((w.aligned r).2 j).2.2.2 with zero | ⟨x,mem,eq,small,early⟩
    · exact .inl zero
    rw [← w.reflect key r] at mem
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    let a := w.grant key r p
    change a.post.head < 2147483648 at small
    exact .inr ⟨a,List.mem_map_of_mem hp,a.post.head,eq.trans (Nat.mod_eq_of_lt (Nat.lt_trans small
      (by decide : 2147483648 < 4294967296))).symm,rfl,small,early⟩

#assert_proof_axioms before
#assert_proof_axioms reuseAll
#assert_proof_axioms control
end Evidence

-- The cross-reader statement and downstream Check hold for the same log.
def Claim (m : Group) (xs : List Entry) : Prop :=
  Nonempty (Evidence m xs) ∧
  (∀ x ∈ xs, ∀ r, ∀ q : Fin (m.rows r).length, q.val < x.2.1 →
    (m.rows r)[q].finish < x.2.2) ∧
  (∀ a r, ∀ q : Fin (m.rows r).length, ∀ j : Fin (m.rows a).length,
    q.val < j.val → q.val % 4 = j.val % 4 →
    (m.rows r)[q].finish < (m.rows a)[j].admit) ∧
  (∀ r, Check (m.rows r)) ∧
  ∀ x ∈ xs, x.1 + 2 ≤ x.2.1

theorem close (w : Evidence m xs) (key : Transport.Queue) : Claim m xs := by
  refine ⟨⟨w⟩,w.before,w.reuseAll,fun r => (w.control key r).checked,?_⟩
  intro x mem
  rw [← w.records] at mem
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
  have step := w.cert (List.mem_reverse.mp h)
  have changeHead := step.update
  have inc := step.advances
  change i.pre.head + 2 ≤ i.post.head
  simp only [Credit.coordinate, Group.cfg] at changeHead
  split at changeHead <;> try contradiction
  split at changeHead
  · split at changeHead <;> rw [← Option.some.inj changeHead] at inc ⊢
    · simp at inc
    · simp only at inc
      have gap := (Credit.commitHead_minimum_whole_delta inc).2
      simp only
      have eq := (Credit.commitHead_minimum_whole_delta inc).1
      omega
  · contradiction

#assert_proof_axioms close

end N9.Handoff.Cache.Fixed.Rdma.Eight
