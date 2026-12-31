import ActiveFull
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph Prehead Device Check Trace
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

structure LedgerData where
  hs0 : List Nat
  hs1 : List Nat
  ss0 : Reports
  ss1 : Reports
  bs0 : List Ranges
  bs1 : List Ranges
  measured : Rows
  periods : List Batch
  snap : List Record
  scalar : List Extra

-- Link the retained control values, phase observations and scatter
-- destination to this launch's own job and output streams. Credit can
-- be consumed more than once and need not equal a fixed formula.
def linked (j : Nat) (z : Row) (job : Fin 2 × Nat) (r : Record) :=
  z.j = j ∧ z.domain = job.1.val ∧ z.q = job.2 ∧
  z.target = r.row ∧ z.grant = r.head ∧ z.tailValue = r.tail ∧ z.tag = r.first

instance (j : Nat) (z : Row) (job : Fin 2 × Nat) (r : Record) :
    Decidable (linked j z job r) := by unfold linked; infer_instance

def matchedRows (d : LedgerData) (rows : List Row) :=
  ∀ z ∈ ((rows.zip (jobs d.measured 7)).zip d.snap).zipIdx,
    linked z.2 z.1.1.1 z.1.1.2 z.1.2

instance (d : LedgerData) (rows : List Row) : Decidable (matchedRows d rows) := by
  unfold matchedRows; infer_instance

-- The producer's selected queue has two hits per publication. Consumer
-- observations and return stores are not required to share those cuts.
def publications (d : LedgerData) :=
  2*d.periods.length = (jobs d.measured 7).length ∧
  ∀ z ∈ d.periods.zipIdx, covers (jobs d.measured 7) z.2 z.1

instance (d : LedgerData) : Decidable (publications d) := by unfold publications;infer_instance

structure LedgerOK (d : LedgerData) (rows : List Row) : Prop where
  fit0 : Fits d.hs0 d.ss0 d.bs0
  fit1 : Fits d.hs1 d.ss1 d.bs1
  pair : Checked d.bs0 d.bs1 d.measured
  empty : ∀ r : Peer, r ≠ 7 → jobs d.measured r = []
  whole : (jobs d.measured 7).length = 128
  size : rows.length = 128
  hits : publications d
  validX : Check.valid 0 ids ids Trace.base (jobs d.measured 7) d.snap
  validFields : sequenced Sampled.src (jobs d.measured 7) d.scalar
  matched : matchedRows d rows

namespace LedgerOK
variable {d : LedgerData} {rows : List Row} (h : LedgerOK d rows)
include h

theorem joint : Device.Joint false d.hs0 d.hs1 d.ss0 d.ss1 d.bs0 d.bs1 d.measured :=
  joinRows h.fit0 h.fit1 h.pair

theorem atTicket (j : Nat) (hj : j < rows.length) (hg : j < (jobs d.measured 7).length) :
    linked j rows[j] (jobs d.measured 7)[j] (d.snap[j]'(h.validX.2.1 ▸ hg)) := by
  have hu : j < d.snap.length := h.validX.2.1 ▸ hg
  apply h.matched (((rows[j],(jobs d.measured 7)[j]),d.snap[j]),j)
  exact List.mem_iff_getElem?.mpr ⟨j,by
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_zipIdx,List.getElem_zip,
        List.getElem_zip,Nat.zero_add]⟩

theorem pick (j : Nat) (hj : j < rows.length) (hg : j < (jobs d.measured 7).length) :
    (jobs d.measured 7)[j] = (Four.producer rows[j],rows[j].q) := by
  obtain ⟨_,same,tok,_⟩ := h.atTicket j hj hg
  refine Prod.ext (Fin.ext ?_) tok.symm
  change _ = rows[j].domain % 2
  rw [same,Nat.mod_eq_of_lt (Fin.isLt _)]

theorem generationAt {E : Type} {X : Execution E Nat}
    {pc : Fin 2 → Peer → Lane → Nat → E}
    (events : Device.Transfers X pc d.measured false)
    (j : Nat) (hj : j < rows.length) :
    let L := Device.build h.pair events
    let s := Four.producer rows[j]
    let q := rows[j].q
    L.generation s 7 q = j ∧ L.observed s 7 q = j ∧
    (∀ b, X.cause (events.service s 7 q b) (events.tx 7 j)) ∧
    X.cause (events.tx 7 j) (pc s 7 0 (4*q+3)) := by
  have hg : j < (jobs d.measured 7).length := by rw [h.whole,← h.size];exact hj
  let i : Fin (jobs d.measured 7).length := ⟨j,hg⟩
  have pickJob := h.pick j hj hg
  have gen := (Device.build h.pair events).indexed 7 i
  change let z := (jobs d.measured 7)[j]
         (Device.build h.pair events).generation z.1 7 z.2 = j ∧
         (Device.build h.pair events).observed z.1 7 z.2 = j at gen
  rw [pickJob] at gen
  refine ⟨gen.1,gen.2,?_,?_⟩
  · intro b
    have edge := events.notify 7 i b
    change X.cause (events.service (jobs d.measured 7)[j].1 7 (jobs d.measured 7)[j].2 b)
      (events.tx 7 j) at edge
    rw [pickJob] at edge
    exact edge
  · have edge := events.resume 7 i
    change X.cause (events.tx 7 j) (pc (jobs d.measured 7)[j].1 7 0
      (4*(jobs d.measured 7)[j].2+3)) at edge
    rw [pickJob] at edge
    exact edge

#assert_proof_axioms joint
#assert_proof_axioms generationAt
end LedgerOK
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
