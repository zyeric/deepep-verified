import ParamMerge
import ParamMap
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch (Cmd Inst Base idUnique addPair W32)
namespace Q
variable {q : Q}

def spec (d : Input) (s : D) (t : Nat) : F → Nat
  | .domain => s.val
  | .idx k => N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Pack.localize
      d.lo d.experts (d.data s t (.idx k))
  | .weight k => N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Pack.filterWeight
      (N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Pack.localize
        d.lo d.experts (d.data s t (.idx k))) (d.data s t (.weight k))
  | f => d.data s t f

def Correct (d : Input) (p : Prefix) (e : q.Ex) (s : D) (t : Nat) :=
  ∃ j : q.I, q.src j=s ∧ q.token j=t ∧
    (∀ i : q.I, q.src i=s → q.token i=t → i=j) ∧
    (∀ l, scatter e p j l = q.base s + q.ordinal j) ∧
    (∀ i : q.I, q.row i=q.row j → i=j) ∧
    (∀ a, e.readsFrom (.load j a) = .put j a.field) ∧
    (∀ f, e.readsFrom (.fetch j f) = .emit j f ∧ e.readValue (.fetch j f) = spec d s t f)

theorem Run.exactly {h : q.Valid} {v : Values q} {e : q.Ex} {d : Input} {p : Prefix}
    (r : Run d h v e) (hp : p.matchesQ q) (hd : legal d q) (s : D) (t : Nat) :
    t ∈ q.targets s ↔ Correct d p e s t := by
  rw [h.route.complete]
  constructor
  · rintro ⟨j,rfl,rfl⟩
    refine ⟨j,rfl,rfl,fun i a b => h.route.unique i j a (.inl b),r.shuffle hp j,
      fun i => h.route.disjoint i j,r.slot j,?_⟩
    intro f
    refine ⟨r.output j f,?_⟩
    rw [r.consume hd]
    cases f <;> rfl
  · rintro ⟨j,same,tok,_⟩;exact ⟨j,same,tok⟩

-- Both directions, including the absent-token case, for arbitrary routing.
-- The mask field drives filtering and is also the returned metadata.
def selectMask (d : Input) (dst : Fin 8) : Merge.Mask :=
  fun s t => (d.data s t .mask).testBit dst.val

theorem routed (d : Input) (dst : Fin 8) (ds : List D) (base cap : Nat)
    (stop : Nat → Nat) (cuts : List Nat) (credit : Credit) (p : Prefix)
    (pos : 0 < cap) (sorted : cuts.Pairwise (· ≤ ·))
    (batches : ∀ j, (Merge.queue (selectMask d dst) ds base cap stop cuts).bounds j) :
    let q := Merge.queue (selectMask d dst) ds base cap stop cuts
    let h := Merge.queueValid (selectMask d dst) ds base cap stop cuts pos sorted batches
    credit.fits q → p.matchesQ q → legal d q →
      (∀ init, ∃ v : Values q, v.initial=init ∧ ∃ e, Run d h v e ∧ credit.Matches e) ∧
      (∀ v e, Run d h v e → ∀ s t, (t < ds.count s ∧ selectMask d dst s t = true) ↔
        Correct d p e s t) := by
  intro q h ok hp hd
  refine ⟨Credit.witness h ok d hd,?_⟩
  intro v e r s t
  rw [← r.exactly hp hd, h.route.complete]
  exact (Merge.generatedSelected _ _ _ _ _).symm

def Verified (a : Sample) :=
  let q := a.record.q
  let p := a.record.p
  ∃ h : q.Valid, p.matchesQ q ∧ small p q ∧ a.credit.fits q ∧
    (∀ l : Lane, p.r0 l.val=q.n) ∧
    ∀ d : Input, legal d q →
    (∀ init, ∃ v : Values q, v.initial=init ∧ ∃ e, Run d h v e ∧ a.credit.Matches e) ∧
    ∀ v e, Run d h v e →
      (∀ s t, t ∈ q.targets s ↔ Correct d p e s t) ∧
      ∀ j : q.I, a.record.rows[j.val]? = some (stamp q j) ∧
        ∀ img z l c u, occurs img z p j l c u →
          active p j l c ∧ u=inst img z j l c ∧ ∀ i, i<u.width → links h e j l c i

theorem verify {a : Sample} (ok : a.check) : Verified a := by
  have h := Record.valid ok.1
  have hp := Record.prefixOK ok.1
  refine ⟨h,hp,ok.2.1,ok.2.2,Prefix.remaining _ hp h,?_⟩
  intro d hd
  refine ⟨Credit.witness h ok.2.2 d hd,?_⟩
  intro v e r
  refine ⟨r.exactly hp hd,fun j => ⟨ok.1.2.2.2.2.2.2.2 j,?_⟩⟩
  intro img z l c u op
  have parts := (exhaustive h hp img z j l c u).mp op
  exact ⟨parts.1,parts.2,r.reverseByte hp img z j l c u op⟩

#assert_proof_axioms routed
#assert_proof_axioms verify
end Q
end CommVerify.DeepEP.Normal
