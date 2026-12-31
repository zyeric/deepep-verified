import ActiveSpan
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

-- A single transfer template, factored losslessly by the extractor
-- only after checking every individual record, including multiplicity.
structure Kind where
  reads : List Span
  deposits : List Span
  outputs : List Span

def outX : Span := ⟨6,480,0,1536⟩
def outID (k : Nat) : Span := ⟨7,480+k,8*k,8⟩
def outWt (k : Nat) : Span := ⟨8,480+k,4*k,4⟩

def correct (k : Kind) := k.reads = readsOf ∧ k.deposits = [bulkST] ∧
  k.outputs = [outX] ++ (List.range 4).map outID ++ (List.range 4).map outWt

instance (k : Kind) : Decidable (correct k) := by unfold correct;infer_instance

-- Each row preserves the *actual* sender, source ticket, retained
-- head and observed tail, row cursor and head instruction (if any).
structure Row where
  j : Nat
  domain : Nat
  q : Nat
  target : Nat
  grant : Nat
  tailValue : Nat
  tag : Nat
  refunds : List Span

def endAt (j : Nat) := max 4 (2*(j/2)+2)
def headAt (j : Nat) := if j < 4 then 0 else max 4 (2*(j/2)-2)
def releaseAt (j : Nat) : List Span :=
  if j+1 = endAt j then [⟨if j = 127 then 9 else 10,480,101660,4⟩] else []

def fits (j : Nat) (z : Row) :=
  z.j = j ∧ z.domain < 2 ∧ z.q < 64 ∧ z.target = 128*z.domain + z.q ∧
  z.grant = headAt j ∧ z.tailValue = endAt j ∧ z.refunds = releaseAt j ∧
  z.tag = 0x3f001080 + 1024*z.domain + z.q

def aligned (rows : List Row) :=
  rows.length = 128 ∧ (∀ z ∈ rows.zipIdx, fits z.2 z.1) ∧ (rows.map Row.target).Nodup

instance (j : Nat) (z : Row) : Decidable (fits j z) := by unfold fits;infer_instance
instance (rows : List Row) : Decidable (aligned rows) := by unfold aligned;infer_instance

theorem position {rows : List Row} (h : aligned rows) (j : Nat) (hj : j < rows.length) :
    fits j rows[j] := by
  apply h.2.1 (rows[j],j)
  exact List.mem_iff_getElem?.mpr ⟨j,by
    rw [List.getElem?_eq_getElem (by simp;omega), List.getElem_zipIdx,Nat.zero_add]⟩

theorem slot {rows : List Row} (h : aligned rows) (j : Nat) (hj : j < rows.length) :
    let z := rows[j]
    z.j = j ∧ z.grant = headAt j ∧ z.tailValue = endAt j ∧ z.refunds = releaseAt j ∧
    (4 ≤ j → j-4 < z.grant ∧ z.grant ≤ j) ∧ j < z.tailValue ∧ z.tailValue ≤ 128 := by
  obtain ⟨eq,_,_,_,g,t,r,_⟩ := position h j hj
  have len := h.1
  refine ⟨eq,g,t,r,?_⟩
  rw [g,t];unfold headAt endAt; split <;> omega

theorem merged : releaseAt 1 = [] ∧ releaseAt 3 = [⟨10,480,101660,4⟩] ∧
    headAt 4 = 4 ∧ headAt 4 ≠ creditAt 4 := by decide

#assert_proof_axioms slot
#assert_proof_axioms merged
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
