import W2PlusOrder

/-! Separate any two reversed labels. A queue read has a causal RF
source. An ingress read can have a noncausal RF source, but that source
is a plane write: it is neither a payload hit nor a queue emit. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Reference (Parts Component)
open Chain (Reader ByteIx)
set_option maxRecDepth 32768
set_option maxHeartbeats 1750000
variable {p : D → Safe.Plan} {t : Parts p} (norm : Parts.Normalized t)
  (ex : ∀ d c, Exact (t d c))

def NotPlaneStore (j : (raw t).E) :=
  ∀ d c s, (raw t).p.access j = .write → j.1 ≠ .ingress d c s

include ex in
theorem separation (i j : (raw t).E) (ne : i ≠ j)
    (absent : ¬ (sparse norm).x.cause j i) (avoid : NotPlaneStore (t := t) j) :
    Split (sparse norm).graph i j := by
  let live := fun k => k ≠ j ∧ ¬ (sparse norm).x.cause j k
  refine ⟨live,⟨ne,absent⟩,fun h => h.1 rfl,?_,?_⟩
  · intro x y e seen
    refine ⟨?_,fun a => seen.2 ((sparse norm).valid.causeTrans a e)⟩
    intro eq
    subst x
    exact seen.2 e
  rintro ⟨tag,v⟩ kept rd
  have native := fun d c => (ex d c).toNative
  cases tag with
  | ingress d c s =>
    have wr := (sparse norm).valid.rfIsWrite (r := ⟨.ingress d c s,v⟩) rd
    refine ⟨?_,planeTarget norm native j d c s _⟩
    intro eq
    rw [eq] at wr
    exact avoid d c s wr ((congrArg Sigma.fst eq).symm)
  | queue d c r =>
    have before : (sparse norm).x.cause
        ((sparse norm).x.readsFrom ⟨.queue d c r,v⟩) ⟨.queue d c r,v⟩ :=
      .keep (.inr (.both ((ex d c).causalRF r v rd)))
    refine ⟨?_,fun e => kept.2 ((sparse norm).valid.causeTrans e before)⟩
    intro eq
    rw [eq] at before
    exact kept.2 before

def byte (d c : D) (r : Reader) (i : ((p d).q c r).I) (a : ByteIx) : (raw t).E :=
  (Parts.capture norm d).ingress (g := t.graph) (r := r) ⟨c,i⟩ a

def out (d c : D) (r : Reader) (i : ((p d).q c r).I) (f : F) : (raw t).E :=
  (Parts.capture norm d).ev c r (.emit i f)

theorem outAllowed (d c : D) (r : Reader) (i : ((p d).q c r).I) (f : F) :
    NotPlaneStore (t := t) (out norm d c r i f) := by
  intro _ _ _ _ eq
  cases eq

include ex in
theorem byteAllowed (d c : D) (r : Reader) (i : ((p d).q c r).I) (a : ByteIx) :
    NotPlaneStore (t := t) (byte norm d c r i a) := by
  intro _ _ _ wr
  exact False.elim ((ex d c).taken (Capture.origin (p d) (r := r) ⟨c,i⟩).1 r
    (Capture.index (p d) (r := r) ⟨c,i⟩) a wr)

include ex in
theorem byteReader (d c : D) (r s : Reader) (i : ((p d).q c r).I)
    (j : ((p d).q c s).I) (a b : ByteIx)
    (hit : byte norm d c r i a = byte norm d c s j b) : r = s := by
  let ch := (p d).chan c
  have tags : Component.ingress d c (ch.selectedAt r i).1 =
      Component.ingress d c (ch.selectedAt s j).1 := congrArg Sigma.fst hit
  exact (ex d c).readers (Component.ingress.inj tags).2.2 (r := r) (r' := s)
    (i := Capture.index (p d) (r := r) ⟨c,i⟩) (j := Capture.index (p d) (r := s) ⟨c,j⟩)
    (b := a) (e := b) (Sigma.mk.inj hit).2

theorem separatedKey {i j : (raw t).E} (apart : key i.1 ≠ key j.1)
    (avoid : NotPlaneStore (t := t) j) (ex : ∀ d c, Exact (t d c)) :
    Split (sparse norm).graph i j :=
  separation norm ex i j (fun eq => apart (congrArg (fun z : (raw t).E => key z.1) eq))
    (fun e => apart (localKey norm e).symm) avoid

include ex in
theorem outputBeforeHit (d c : D) (r s : Reader) (i : ((p d).q c r).I)
    (j : ((p d).q c s).I) (f : F) (b : ByteIx)
    (gap : r = s → ((p d).q c r).batch i ≤ j.val) :
    Split (sparse norm).graph (out norm d c r i f) (byte norm d c s j b) := by
  have native := fun d c => (ex d c).toNative
  refine separation norm ex _ _ ?_ ?_ (byteAllowed norm ex d c s j b)
  · intro eq
    have bad : Component.queue d c r = .ingress d c (Capture.origin (p d) (r := s) ⟨c,j⟩).1 :=
      congrArg Sigma.fst eq
    cases bad
  intro path
  have empty := quiet native (d := d) (c := c)
    (s := (Capture.origin (p d) (r := s) ⟨c,j⟩).1)
    (((t d c).flow.graph (Capture.origin (p d) (r := s) ⟨c,j⟩).1).take s true
      (Capture.index (p d) (r := s) ⟨c,j⟩) b)
  rcases via norm path with old|⟨x,y,left,chosen,right⟩
  · exact empty _ old
  obtain ⟨d',r',⟨c',k⟩,a,l,rfl,rfl⟩ := chosen
  have tags : Component.queue d' c' r' = .queue d c r := weakTag (t := t) right
  obtain ⟨hd,hc,hr⟩ := Component.queue.inj tags
  subst d'
  subst c'
  subst r'
  have same : byte norm d c s j b = byte norm d c r k a := left.resolve_right (empty _)
  have rs := byteReader norm ex d c s r j k b a same
  subst s
  have id := identity norm native d c r j k b a same
  subst k
  have reverse : (raw t).x.cause (out norm d c r i f)
      ((Parts.capture norm d).ev c r (.put j l)) :=
    .inr (.both ((ex d c).next r i j f l (gap rfl)))
  rcases right with same|old
  · have loop := (congrArg (fun y => (raw t).x.cause (out norm d c r i f) y) same).mp reverse
    exact (raw t).ok.causeIrrefl _ loop
  exact (raw t).ok.causeIrrefl _ ((raw t).ok.causeTrans reverse old)

include ex in
theorem outputBeforeOutput (d c : D) (r s : Reader) (i : ((p d).q c r).I)
    (j : ((p d).q c s).I) (f k : F)
    (gap : r = s → ((p d).q c r).batch i ≤ j.val) :
    Split (sparse norm).graph (out norm d c r i f) (out norm d c s j k) := by
  by_cases eq : r = s
  · subst s
    have order : (sparse norm).x.cause (out norm d c r i f) (out norm d c r j k) :=
      .keep (.inr (.both ((ex d c).following r i j f k (gap rfl))))
    refine separation norm ex _ _ ?_ (fun back =>
      (sparse norm).valid.causeIrrefl _ ((sparse norm).valid.causeTrans order back)) (outAllowed norm d c r j k)
    intro id
    rw [id] at order
    exact (sparse norm).valid.causeIrrefl _ order
  have apart : Component.queue d c s ≠ .queue d c r := fun e =>
    eq (Component.queue.inj e).2.2.symm
  refine separation norm ex _ _ (fun id => apart (congrArg Sigma.fst id.symm)) ?_ (outAllowed norm d c s j k)
  intro back
  rcases (sparse norm).upper back with old|raised
  · exact apart (oldTag (t := t) old)
  exact Nat.lt_irrefl 1 raised

#assert_proof_axioms separation
#assert_proof_axioms byteReader
#assert_proof_axioms separatedKey
#assert_proof_axioms outputBeforeHit
#assert_proof_axioms outputBeforeOutput
end Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
