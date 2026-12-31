import W2PlusEvery

/-! Before completion no appended host event is in the least cone.
This also detects the end in a launch with no payload: the appended
signal still exists. We are specifying a logical membership cut, not
a physical observation time or host scheduling guarantee. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO W2PO.Sparse
open _root_.W2.Mask (Past Backed backward)
open DHost.Append (Node)
set_option maxRecDepth 49152
set_option maxHeartbeats 5800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
  {g : Graph}

def ClosedSet (g : Graph) (s : g.E → Prop) :=
  Past g.x s ∧ Backed g.p g.x s

theorem liftOne {d} {m : Direct.Map v d n g.E g.A}
    (inv : DHost.Inventory g.p g.x m) {s} (ok : ClosedSet g s) :
    ClosedSet (DHost.Append.graph g inv) (Split.pop (g := g) s) := by
  constructor
  · intro x y edge live
    cases y with
    | keep y =>
      cases x with
      | keep x => exact ok.1 x y edge live
      | _ => exact False.elim edge
    | _ => exact False.elim live
  intro x live rd
  cases x with
  | keep x => exact ok.2 x live rd
  | _ => exact False.elim live

def onlyB (z : DeviceView v n u g) (cut : Cut v n) :
    (DeviceView.bothGraph cut z).E → Prop :=
  Split.pop (g := DeviceView.nextGraph cut z 0) (Split.pop (g := g) (fun _ => True))

theorem liftBoth (z : DeviceView v n u g) (cut : Cut v n) :
    ClosedSet (DeviceView.bothGraph cut z) (onlyB z cut) :=
  liftOne (DeviceView.inventory cut (DeviceView.add cut z 0) 1)
    (liftOne (DeviceView.inventory cut z 0)
      (show ClosedSet g (fun _ => True) from ⟨fun _ _ _ _ => trivial,fun _ _ _ => trivial⟩))

theorem liftC (z : DeviceView v n u g) (a : Source v n u)
    (p : Schedule (bridge z a).graph) {s} (ok : ClosedSet g s) :
    ClosedSet p.graph (Split.cells (g := g) a.g s) := by
  constructor
  · refine ((bridge z a).past_iff (Split.cells (g := g) a.g s)).mpr ?_
    constructor
    · rintro x y (lt|same)
      · exact False.elim (Nat.lt_irrefl 0 lt)
      cases same with
      | @both k x y h =>
        cases k
        · exact ok.1 x y h
        · exact fun _ => True.intro
    rintro _ _ ⟨_,_,_,_,_,rfl,_⟩ _
    exact True.intro
  rintro ⟨k,x⟩ live rd
  cases k
  · exact ok.2 x live rd
  exact True.intro

variable (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)

theorem interior :
    let q := product fit h done a
    ∃ s, ClosedSet q.source.g s ∧ (∃ e, ¬ s e) ∧
      (∀ d r j f, ¬ s (q.observers.host d r j f)) ∧
      (∀ i t, Combined q i t → s i) := by
  intro q
  let b := channels u h done fit
  let size := rings u h done fit
  let cut := atCut h.cold done
  let init := initial b (run b) size (standard b) (calls b)
  let g := shell b (run b) size (standard b) (calls b) cut
  let z := (front b (run b) size (standard b) (calls b) cut).view size
  let r0 := bridge z a
  let schedule := Overlay.schedule (g := r0.graph)
    (z := z.move (Device.embed (top g) r0)) (m := Collate.maps g a.g a.m)
    (Device.need (top g) r0 (z := z) (m := a.m) (cover z a))
  refine ⟨Split.cells (g := g) a.g (onlyB init cut),liftC z a schedule (liftBoth init cut),
    ⟨Collate.device g a.g Node.signal,fun bad => bad⟩,?_,?_⟩
  · intro d r j f
    rcases two d with rfl|rfl <;> exact fun bad => bad
  rintro _ _ (⟨⟨_,_,_,_,face⟩,rfl,rfl⟩|⟨_,_,_,_,op,rfl,rfl⟩)
  · cases face <;> exact True.intro
  cases op <;> exact True.intro

theorem hostGate :
    let q := product fit h done a
    ∀ k, ((∀ i, prefixAt q k i) ↔ v.Finished k) ∧
      (∀ d r j f, prefixAt q k (q.observers.host d r j f) ↔ v.Finished k) := by
  intro q k
  obtain ⟨s,closed,⟨e,no⟩,host,visible⟩ := interior fit h done a
  have outside (i) (bad : ¬ s i) : prefixAt q k i ↔ v.Finished k := by
    refine ⟨?_,fun stop => .inl stop⟩
    rintro (stop|⟨j,t,path,ev,_⟩)
    · exact stop
    exact False.elim (bad (backward closed.2 closed.1 path (visible _ _ ev)))
  exact ⟨⟨fun all => (outside e no).mp (all e),fun stop _ => .inl stop⟩,
    fun d r j f => outside _ (host d r j f)⟩

#assert_proof_axioms liftOne
#assert_proof_axioms liftBoth
#assert_proof_axioms liftC
#assert_proof_axioms interior
#assert_proof_axioms hostGate
#print axioms hostGate
end Q1.Progress.Output.Dispatch.W2.Full
