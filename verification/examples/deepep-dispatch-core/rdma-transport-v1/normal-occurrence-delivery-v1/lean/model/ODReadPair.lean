import ODReadOrigin

/-! A native row number pins all admitted field reads on the same cut.
    The two input events can be distinct from the canonical host nodes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F K)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Q1.OccurrenceDelivery.Model (sampleRow memActual)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat} {d : D} {q : Posting t}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}
local notation "cutP" k:arg => _root_.W2.Mask.program (WireBridge.code model0 q H)
  (WireBridge.slice model0 q k)
local notation "cutX" k:arg => _root_.W2.Mask.execution Z (WireBridge.slice model0 q k)
variable {r : R} {j : Nat}

theorem readAtVisit (ok : Consistent (cutP k) (cutX k))
    (x : Visit t d m) (rank : x.row.r = r) (pos : number x = j)
    {f : F} {e : Carrier model0 q ⊕ Pulse.Node}
    (rd : OutputRead u fit h done q H Z k d r j f e) :
    (cutX k).readsFrom e = .inl (emitter model0 q x f) ∧
    (cutX k).readValue e = Q1.OccurrenceDelivery.HostSample.readField model0 d x.row f := by
  obtain ⟨y,yr,yj,_,source,word⟩ := readOrigin u fit h done ok rd
  have eq := sameVisit y x (yr.trans rank.symm) (.inr (yj.trans pos.symm))
  subst y
  exact ⟨source,word⟩

/-- Only the last, signed interpretation uses the local width bound.
    No routing hypothesis or nonzero weight hypothesis is required. -/
theorem readPair (ok : Consistent (cutP k) (cutX k)) (i : K)
    {a b : Carrier model0 q ⊕ Pulse.Node}
    (idx : OutputRead u fit h done q H Z k d r j (.idx i) a)
    (weight : OutputRead u fit h done q H Z k d r j (.weight i) b) :
    ∃ x : Visit t d m, x.row.r = r ∧ number x = j ∧
      (Output.keys B d r)[j]? = some (originKey x) ∧
      (cutX k).readsFrom a = .inl (emitter model0 q x (.idx i)) ∧
      (cutX k).readsFrom b = .inl (emitter model0 q x (.weight i)) ∧
      (cutX k).readValue a = Q1.OccurrenceDelivery.HostSample.readIdx model0 d x.row i ∧
      (cutX k).readValue b = Q1.OccurrenceDelivery.HostSample.readWeight model0 d x.row i ∧
      (cutX k).readValue b < 4294967296 ∧
      (u.lo d r + u.experts d r < 2147483648 →
        (Nvl.Pack.signed ((cutX k).readValue a), (cutX k).readValue b) =
          Nvl.Pack.spec (u.lo d r) (u.experts d r)
            (Nvl.Pack.signed (u.data (originKey x).1 (originKey x).2 (1544+i.val)))
            (u.data (originKey x).1 (originKey x).2 (1548+i.val))) := by
  obtain ⟨x,rank,pos,key,src,val⟩ := readOrigin u fit h done ok idx
  obtain ⟨wsrc,wval⟩ := readAtVisit u fit h done ok x rank pos weight
  refine ⟨x,rank,pos,key,src,wsrc,val,wval,?_,?_⟩
  · rw [wval]
    exact Q1.OccurrenceDelivery.HostSample.weightBound model0 d x.row i
  · subst r
    intro small
    rw [val,wval]
    exact Q1.OccurrenceDelivery.HostSample.fields model0 d x.row i small

/-- One classified read identifies the row for every other admitted read.
    The reference and bound connect this row to the actual receiver list. -/
theorem readRow (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {f : F} {e : Carrier model0 q ⊕ Pulse.Node}
    (rd : OutputRead u fit h done q H Z k d r j f e) :
    ∃ x : Visit t d m, x.row.r = r ∧ number x = j ∧
      (Output.keys B d r)[j]? = some (originKey x) ∧
      sampleReference u fit h done q Z k d x.row = sampleRow model0 d x.row ∧
      sampleRow model0 d x.row ∈ referenceRows u fit h done q Z k ∧
      ∀ g : F, ∀ a : Carrier model0 q ⊕ Pulse.Node,
        OutputRead u fit h done q H Z k d r j g a →
        (cutX k).readsFrom a = .inl (emitter model0 q x g) ∧
        (cutX k).readValue a = (cutX k).readValue
          (hostNode (q := q) u fit h done x.row g) ∧
        (cutX k).readValue a = outputWord u d r (originKey x).1 (originKey x).2 g := by
  have ok := ref.realization.1.cuts k
  obtain ⟨x,rank,pos,key,_,_⟩ := readOrigin u fit h done ok rd
  refine ⟨x,rank,pos,key,sample_eq u fit h done ref bound x.row,?_,?_⟩
  · rw [rows_eq u fit h done ref bound]
    exact (memActual model0 _).mpr ⟨d,x.row,rfl⟩
  intro g a load
  obtain ⟨src,value⟩ := readAtVisit u fit h done ok x rank pos load
  have seen := (Q1.OccurrenceDelivery.HostSample.seen model0 d x.row g).value
  refine ⟨src,value.trans (rowValue u fit h done ref bound x.row g).symm,?_⟩
  subst r
  exact value.trans (seen.trans (fromInput u d x.row.r (originKey x).1 (originKey x).2 g))

#assert_proof_axioms readAtVisit
#assert_proof_axioms readPair
#assert_proof_axioms readRow
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
