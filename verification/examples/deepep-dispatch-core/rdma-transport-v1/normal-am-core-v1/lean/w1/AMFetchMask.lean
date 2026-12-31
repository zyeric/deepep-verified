import AMFetchQueue
import W2RiseLive

/-! Exclude the B queue fetches from the least predecessor cone of
all Combined labels. Both host append layers preserve the exclusion.
The added Rise edges start at already labelled events. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FetchCut
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO W2PO.Sparse
open W2.Full (ClosedSet Combined prefixAt)
open _root_.W2.Mask (Cone backward)
set_option maxRecDepth 65536
set_option maxHeartbeats 19500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n}
local notation "b0" => channels u h done fit

def Interior (q : Supplied u fit h done) :=
  ∃ s, ClosedSet q.source.g s ∧ (∀ i t, Combined q i t → s i) ∧
    (∀ d c r, ∀ i : ((Consumer.plan b0 d).q c r).I, ∀ f,
      ¬ s ((q.placed.received d).ev c r (.fetch i f))) ∧
    ∀ d r j f, ¬ s (q.observers.host d r j f)

def Outside (q : Supplied u fit h done) (i : q.source.g.E) :=
  (∀ j t, Combined q j t → ¬ Cone q.source.g.p q.source.g.x i j) ∧
  ∀ k, prefixAt q k i ↔ v.Finished k

theorem outside {q : Supplied u fit h done} {s : q.source.g.E → Prop}
    (cut : ClosedSet q.source.g s) (marks : ∀ i t, Combined q i t → s i)
    {i} (missing : ¬ s i) : Outside q i := by
  have no : ∀ j t, Combined q j t → ¬ Cone q.source.g.p q.source.g.x i j :=
    fun j t visible path => missing (backward cut.2 cut.1 path (marks j t visible))
  refine ⟨no,fun k => ⟨?_,fun stop => .inl stop⟩⟩
  rintro (stop|⟨j,t,path,ev,_⟩)
  · exact stop
  exact (no j t ev path).elim

theorem Interior.fetch {q : Supplied u fit h done} (boundary : Interior q)
    (d c : D) (r : R) (i : ((Consumer.plan b0 d).q c r).I) (f : F) :
    Outside q ((q.placed.received d).ev c r (.fetch i f)) := by
  obtain ⟨_,cut,marks,queue,_⟩ := boundary
  exact outside (q := q) cut marks (queue d c r i f)

theorem Interior.host {q : Supplied u fit h done} (boundary : Interior q)
    (d : D) (r : R) (j : Nat) (f : F) : Outside q (q.observers.host d r j f) := by
  obtain ⟨_,cut,marks,_,host⟩ := boundary
  exact outside (q := q) cut marks (host d r j f)

variable (fit h done) (a : Source v n u)

theorem productInterior : Interior (product fit h done a) := by
  let b := channels u h done fit
  let size := rings u h done fit
  let cut := atCut h.cold done
  let init := initial b (run b) size (standard b) (calls b)
  let norm := Original.normalized b (run b) (standard b)
  let g := shell b (run b) size (standard b) (calls b) cut
  let z := (front b (run b) size (standard b) (calls b) cut).view size
  let r0 := bridge z a
  let schedule := Overlay.schedule (g := r0.graph)
    (z := z.move (Device.embed (top g) r0)) (m := Collate.maps g a.g a.m)
    (Device.need (top g) r0 (z := z) (m := a.m) (cover z a))
  let inner := Split.pop (g := (sparse norm).graph) (kept (Original.parts b (run b)))
  let outer := Split.pop (g := DeviceView.nextGraph cut init 0) inner
  have shellCut : ClosedSet g outer :=
    W2.Full.liftOne (DeviceView.inventory cut (DeviceView.add cut init 0) 1)
      (W2.Full.liftOne (DeviceView.inventory cut init 0) (closed norm (parts b)))
  refine ⟨Split.cells (g := g) a.g outer,W2.Full.liftC z a schedule shellCut,?_,?_,?_⟩
  · rintro _ _ (⟨⟨_,_,_,_,face⟩,rfl,rfl⟩|⟨_,_,_,_,op,rfl,rfl⟩)
    · cases face <;> exact True.intro
    cases op <;> exact True.intro
  · exact fun _ _ _ _ _ bad => bad
  intro d r j f
  rcases two d with rfl|rfl <;> exact fun bad => bad

theorem riseInterior : Interior (W2.Rise.connect fit h done a) := by
  let q := product fit h done a
  let r := W2.Full.framed fit h done a
  let z := W2.Rise.connect fit h done a
  obtain ⟨s,cut,marks,queue,host⟩ := productInterior fit h done a
  have rails : W2.Full.Rails q (fun i j => s j → s i) := by
    intro d x j _ byte f k
    obtain ⟨t,path⟩ := Output.line h.cold x.actual
    have hit := W2PO.Sparse.Window.allHits q d j.1 x.r j.2 byte
    exact ⟨fun _ => marks _ _ (.inl hit),
      fun _ => marks _ _ (.inr ⟨d,x,t,path,.pull f,rfl,rfl⟩)⟩
  have added := (W2.Full.exactEdges fit h done a (fun i j => s j → s i)).mpr rails
  have same : Combined z = Combined q := W2.Rise.tags q r (W2.Rise.separated fit h done a)
  refine ⟨s,⟨(r.past_iff s).mpr ⟨cut.1,added⟩,cut.2⟩,?_,queue,host⟩
  intro i t tag
  exact marks i t ((congrFun (congrFun same i) t).mp tag)

#assert_proof_axioms outside
#assert_proof_axioms Interior.fetch
#assert_proof_axioms Interior.host
#assert_proof_axioms productInterior
#assert_proof_axioms riseInterior
#print axioms productInterior
#print axioms riseInterior
end Q1.Progress.Output.Dispatch.Late.Night.AM.FetchCut
