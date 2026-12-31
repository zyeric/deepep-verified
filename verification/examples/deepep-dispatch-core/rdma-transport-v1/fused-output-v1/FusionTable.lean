import FusionPlan
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan
variable (t : Plan)

def boundary (d : LedgerData) (s : Fin 2) (r : Peer) (k : Nat) :=
  let v := t.visit s r k
  let next := t.visit s r (k+1)
  let m := v.sampled
  let ss := if s = 0 then d.ss0 else d.ss1
  let last := v.doneAt
  let endReport := t.visit s r last
  k ≤ v.offer ∧ v.offer ≤ k+1 ∧ v.offer < 32 ∧
  t.tail s v.offer < v.observe ∧
  (v.offer+1 < 32 → v.observe < t.tail s (v.offer+1)) ∧
  v.observe < v.work ∧ v.work+210 < v.report ∧
  k ≤ last ∧ last ≤ v.offer ∧ endReport.doneAt = last ∧
  endReport.report = v.report ∧ v.report < v.last ∧
  (k+1 < 32 → v.last = next.last ∧
    (if k < last then next.work = v.work ∧ next.observe = v.observe ∧ next.offer = v.offer
     else v.report < next.work ∧ (if v.offer > k then next.observe = v.observe ∧
       next.offer = v.offer else v.report < next.observe))) ∧
  (r = 7 → last = k) ∧ (r ≠ 7 → last = v.offer) ∧
  (ss[k]?).map (fun a => (a.1,(a.2[r.val]?).getD none)) =
    some (2*k+2,if m = 0 then none else some (2*m)) ∧
  v.scan < t.head s k ∧ (k > 0 → t.head s (k-1) < v.scan) ∧
  (if m = 0 then v.last < v.scan else
    k < m ∧ m ≤ 32 ∧ (t.visit s r (m-1)).doneAt = m-1 ∧
    (t.visit s r (m-1)).report < v.scan ∧ v.scan < v.last ∧
    (m < 32 → v.scan < (t.visit s r m).report)) ∧
  v.report < v.scan

def origin (d : LedgerData) (s : Fin 2) (k : Nat) :=
  let w := t.wire s k
  let heads := if s = 0 then d.hs0 else d.hs1
  let i := w.place
  let v := t.visit s 7 k
  (heads[2*k]? = some (2*k-2) ∧ heads[2*k+1]? = some (2*k-2)) ∧
  i < 64 ∧ (t.batch i).src = s ∧ (t.batch i).pair = k ∧
  100 < w.pack ∧ (t.batch i).send = v.work ∧
  (k+1 < 32 → t.tail s k + 50 < (t.wire s (k+1)).pack ∧
    t.head s k < t.head s (k+1) ∧ i < (t.wire s (k+1)).place) ∧
  (2 ≤ k → t.head s (k-2) + 10 < w.pack ∧ w.pack + 20 < t.head s (k-1)) ∧
  (k < 2 → w.pack < t.head s 0 ∨ k = 1)

def ranges (t : Plan) (s : Fin 2) (r : Peer) :=
  ((List.range 32).filter fun k => decide (k=0 ∨ (t.visit s r (k-1)).doneAt = k-1)).map
    fun k => List.replicate 2 (decide (r=7)) ++ List.replicate (2*((t.visit s r k).offer-k)) false

instance (d : LedgerData) (s : Fin 2) (r : Peer) (k : Nat) :
    Decidable (t.boundary d s r k) := by unfold boundary;dsimp only;infer_instance
instance (d : LedgerData) (s : Fin 2) (k : Nat) :
    Decidable (t.origin d s k) := by unfold origin;dsimp only;infer_instance

def passes (d : LedgerData) (s : Fin 2) (r : Peer) :=
  ((if s = 0 then d.bs0 else d.bs1)[r.val]?) = some (ranges t s r) ∧
  ∀ i : Fin 32, t.boundary d s r i.val
instance (d : LedgerData) (s : Fin 2) (r : Peer) :
    Decidable (t.passes d s r) := by unfold passes;infer_instance

structure Valid (d : LedgerData) (rows : List Row) : Prop where
  ledger : LedgerOK d rows
  hits : ∀ i : Fin 128, t.point d rows i
  sides : ∀ s, ∀ i : Fin 32, t.origin d s i
  visits : ∀ s r, t.passes d s r
  together : ∀ s r, (t.visit s r 0).last = (t.visit 0 r 0).last

end Plan
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
