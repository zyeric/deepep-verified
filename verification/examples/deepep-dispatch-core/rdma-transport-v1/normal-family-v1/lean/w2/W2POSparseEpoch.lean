import W2POSparseNative
import W2POPairs

/-! On the sparse B generated from the native Joint, an ingress at
least one full capacity beyond an old queue row cannot cause that old
emit. This concerns the specific inversion, not all timestamp choices. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Reference (Parts Component)
open Chain (Reader ByteIx)
set_option maxRecDepth 32768
set_option maxHeartbeats 1350000

variable {p : D → Safe.Plan} {t : Parts p} (norm : Parts.Normalized t)
    (native : ∀ d c, Native (t d c))

def phase : Component → Bool
  | .ingress .. => true
  | .queue .. => false

theorem oldTag {i j : (raw t).E} (h : (raw t).x.cause i j) : i.1 = j.1 := by
  rcases h with lt|same
  · exact False.elim (Nat.lt_irrefl 0 lt)
  · cases same
    rfl

theorem weakTag {i j : (raw t).E} (h : Hull.Weak (raw t).x.cause i j) : i.1 = j.1 :=
  h.elim (congrArg Sigma.fst) (oldTag (t := t))

theorem via {i j} (h : (sparse norm).x.cause i j) :
    (raw t).x.cause i j ∨ Hull.Via (raw t).x.cause (sparse norm).edge i j := by
  refine (Hull.one_way (R := (raw t).x.cause) (A := (sparse norm).edge)
    (fun e => phase e.1) (fun _ _ _ a b => (raw t).ok.causeTrans a b)
    (fun _ _ e => congrArg phase (oldTag (t := t) e)) ?_).mp h
  rintro _ _ ⟨_,_,_,_,_,rfl,rfl⟩
  exact ⟨rfl,rfl⟩

include native in
theorem quiet {d c s} (x : (Parts.family t (.ingress d c s)).E) (y : (raw t).E) :
    ¬ (raw t).x.cause ⟨.ingress d c s,x⟩ y := by
  rintro (lt|same)
  · exact Nat.lt_irrefl 0 lt
  · cases same with
    | both step => exact (native d c).quiet s _ _ step

include native in
theorem identity (d c : D) (r : Reader) (i j : ((p d).q c r).I) (a b : ByteIx)
    (matchByte : (Parts.capture norm d).ingress (r := r) ⟨c,i⟩ a =
      (Parts.capture norm d).ingress (r := r) ⟨c,j⟩ b) : i = j := by
  let k := (p d).chan c
  have tags : Component.ingress d c (k.selectedAt r i).1 =
      Component.ingress d c (k.selectedAt r j).1 := congrArg Sigma.fst matchByte
  have src := (Component.ingress.inj tags).2.2
  have tok := (native d c).identify src (r := r)
    (i := Capture.index (p d) (r := r) ⟨c,i⟩) (j := Capture.index (p d) (r := r) ⟨c,j⟩)
    (b := a) (e := b) (Sigma.mk.inj matchByte).2
  exact selected_inj ((p d).valid c) (r := r) (i := i) (j := j) (Prod.ext src tok)

include native in
theorem notEarlier (d c : D) (r : Reader) (i j : ((p d).q c r).I) (a : ByteIx) (f : F)
    (step : i.val + ((p d).q c r).capacity ≤ j.val) :
    ¬ (sparse norm).graph.x.cause ((capture norm d).ingress (g := (sparse norm).graph) (r := r) ⟨c,j⟩ a)
      ((capture norm d).ev (g := (sparse norm).graph) c r (.emit i f)) := by
  intro path
  have empty := quiet native (d := d) (c := c)
    (s := (Capture.origin (p d) (r := r) ⟨c,j⟩).1)
    (((t d c).flow.graph (Capture.origin (p d) (r := r) ⟨c,j⟩).1).take r true
      (Capture.index (p d) (r := r) ⟨c,j⟩) a)
  rcases via norm path with old|⟨x,y,left,chosen,right⟩
  · exact empty _ old
  obtain ⟨d',r',⟨c',k⟩,b,l,rfl,rfl⟩ := chosen
  have tags : Component.queue d' c' r' = .queue d c r := weakTag (t := t) right
  obtain ⟨hd,hc,hr⟩ := Component.queue.inj tags
  subst d'
  subst c'
  subst r'
  have eq := identity norm native d c r j k a b (left.resolve_right (empty _))
  subst k
  have reverse : (raw t).x.cause ((Parts.capture norm d).ev (g := Parts.graph t) c r (.emit i f))
      ((Parts.capture norm d).ev (g := Parts.graph t) c r (.put j l)) :=
    .inr (.both ((native d c).advance r i j f l step))
  rcases right with same|old
  · have loop := (congrArg (fun y => (raw t).x.cause
        ((Parts.capture norm d).ev (g := Parts.graph t) c r (.emit i f)) y) same).mp reverse
    exact (raw t).ok.causeIrrefl _ loop
  · exact (raw t).ok.causeIrrefl _ ((raw t).ok.causeTrans reverse old)

#assert_proof_axioms oldTag
#assert_proof_axioms weakTag
#assert_proof_axioms via
#assert_proof_axioms quiet
#assert_proof_axioms identity
#assert_proof_axioms notEarlier
#print axioms notEarlier
end Q1.Progress.Output.Dispatch.W2PO.Sparse
