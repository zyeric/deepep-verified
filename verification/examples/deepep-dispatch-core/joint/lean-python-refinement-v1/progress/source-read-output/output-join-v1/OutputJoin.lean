import OutputEdges

namespace N9.Handoff.Output
open CommVerify.EventGraph CommVerify.Completion

abbrev Stores := List (Nat × Row)

-- q is the order in which this receiver processes tickets. j is its
-- scattered output row. No assertion about the read-from source is made.
structure Footprint (g : Graph) (x : Obs) (p : Ports) (mode : WaitMode)
    (q j : Nat) (l : Loc) (r : Row) : Prop where
  access : g.access (p.write q l) = .write
  address : g.address (p.write q l) = (j,l)
  value : g.writeValue (p.write q l) = bytes r l
  fresh : ¬g.initializes (p.write q l)
  ordered : Store mode g x p q l

structure Load (g : Graph) (x : Obs) (p : Ports) (j : Nat) (l : Loc) : Prop where
  access : g.access (p.read j l) = .read
  address : g.address (p.read j l) = (j,l)
  first : x.cause p.start (p.read j l)
  last : x.cause (p.read j l) p.consumed

structure Trace (v : View) (ops : Stores) (out : Nat → Option Row) where
  mode : WaitMode
  g : Graph
  x : Obs
  p : Ports
  legal : Consistent g x
  api : Route x p.finish p.start
  issue : ∀ {q j r}, ops[q]? = some (j,r) → ∀ {l}, active v l →
    Footprint g x p mode q j l r
  loads : ∀ {j}, j ∈ ops.map Prod.fst → ∀ {l}, active v l → Load g x p j l
  -- All noninitial writers are either outputs or ordered after the
  -- observer has finished. Tensor storage must stay live through the read.
  owners : ∀ w, g.access w = .write → g.initializes w ∨ x.cause p.consumed w ∨
    ∃ q j r l, ops[q]? = some (j,r) ∧ active v l ∧ w = p.write q l
  -- Logical snapshot. No condition on memory outside issued coordinates.
  capture : ∀ j, out j = if j ∈ ops.map Prod.fst then
    some (decode v (fun l => x.readValue (p.read j l))) else none

variable {v : View} {ops : Stores} {out : Nat → Option Row}

theorem Trace.source (h : Trace v ops out) (uniq : (ops.map Prod.fst).Nodup)
    {q j : Nat} {r : Row} (atQ : ops[q]? = some (j,r)) {l : Loc} (on : active v l) :
    h.x.readsFrom (h.p.read j l) = h.p.write q l := by
  have w := h.issue atQ on
  have mem : j ∈ ops.map Prod.fst := List.mem_map.mpr ⟨(j,r),List.mem_of_getElem? atQ,rfl⟩
  have rd := h.loads mem on
  have pre := w.ordered.before h.legal
  have follows := h.legal.causeTrans pre (h.legal.causeTrans (h.api.ordered h.legal) rd.first)
  apply h.legal.readsFromUnique rd.access follows
  intro other write addr
  rcases h.owners other write with old|late|⟨t,k,y,b,atT,flag,e⟩
  · exact .inr (.inl (h.legal.initializationCoherent write w.access
      (addr.trans (rd.address.trans w.address.symm)) old w.fresh))
  · exact .inr (.inr (h.legal.causeTrans rd.last late))
  · subst other
    have equal := (h.issue atT flag).address.symm.trans (addr.trans rd.address)
    cases equal
    have qlt : q < (ops.map Prod.fst).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp atQ).choose
    have sameTicket : q = t := (List.Nodup.getElem?_inj qlt uniq).mp (by
      simp only [List.getElem?_map,atQ,atT]; rfl)
    subst t; exact .inl rfl

def Valid (v : View) (ops : Stores) :=
  v = .all → ∀ j r, (j,r) ∈ ops → Fits r

structure Audit (v : View) (ops : Stores) (out : Nat → Option Row)
    extends Trace v ops out where
  valid : Valid v ops

theorem observe (h : Audit v ops out) (uniq : (ops.map Prod.fst).Nodup) (j : Nat) :
    out j = (ops.reverse.lookup j).map (crop v) := by
  have get := Queue.readback (ops:=ops) (out:=fun i => ops.reverse.lookup i) (fun _ => rfl) uniq j
  rw [h.capture]
  cases found : ops.reverse.lookup j with
  | none =>
    have absent : j ∉ ops.map Prod.fst := by
      intro mem
      obtain ⟨⟨_,r⟩,member,rfl⟩ := List.mem_map.mp mem
      have eq := (get r).mpr member
      cases found.symm.trans eq
    rw [ite_eq_right absent]; rfl
  | some r =>
    have mem := (get r).mp found
    rw [ite_eq_left (List.mem_map.mpr ⟨(j,r),mem,rfl⟩)]
    obtain ⟨q,atQ⟩ := List.mem_iff_getElem?.mp mem
    have equal : ∀ l, active v l → h.x.readValue (h.p.read j l) = bytes r l := by
      intro l on
      have rd := h.loads (List.mem_map.mpr ⟨(j,r),mem,rfl⟩) on
      rw [h.legal.valueAgreement rd.access,h.source uniq atQ on,(h.issue atQ on).value]
    rw [same equal]
    cases v with
    | all => rw [recover (h.valid rfl j r mem)]; rfl
    | cached => simp only [decode,crop,bytes,Option.map]

theorem observed (h : Audit .all ops out) (uniq : (ops.map Prod.fst).Nodup) :
    Queue.Observed out ops := by
  intro j
  rw [observe h uniq]
  cases ops.reverse.lookup j <;> rfl

theorem dispatch {s : JointSender.Composition.State} {src : Source} (reach : Reached s)
    (feed : ∀ d r, Feed.Projection src s d r)
    (ok : EndPoint.Accept s)
    (consumed : ∀ d r, (feed d r).run.used = (Feed.lane s d r).receiver.lastReads.length)
    (out : Joint.Snapshot)
    (runs : ∀ d r, Trace .all ((Feed.project reach (feed d r)).stores d r) (out d r)) :
    ∀ d r, (((Feed.project reach (feed d r)).stores d r).map Prod.fst).Nodup ∧
      Queue.Result src d r (out d r) := by
  apply Feed.dispatch reach feed ok consumed out
  intro d r
  have rows := ((Feed.project reach (feed d r)).partialRows (ordered reach d r)).2
  apply observed _ rows.1
  refine ⟨runs d r,?_⟩
  intro _ j row mem
  obtain ⟨img,_,eq⟩ := rows.2.1 j row mem
  rw [eq]
  exact expectedFits _ _ _

#assert_proof_axioms Trace.source
#assert_proof_axioms observe
#assert_proof_axioms observed
#assert_proof_axioms dispatch
end N9.Handoff.Output
