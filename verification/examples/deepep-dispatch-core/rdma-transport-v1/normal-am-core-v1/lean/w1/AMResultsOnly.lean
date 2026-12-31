import AMObserved

/-! Characterize Results on one execution before imposing any program
order hypothesis. In particular, validity of every restricted execution
and correctness of unselected replica reads are not assumed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F Use XWord Q)
open EveningC.SerialCut (program)
open EveningC (Read)
open EveningC.Fields (operand slotInput)
open _root_.W2.Stream (Event Posting Ended take stage store emit byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem fromObservations (ok : Consistent (ordered (program sch) R) X)
    (reads : ∀ r, Used p r → Observes sch X r)
    (deps : ∀ i j, ServedEdge p i j → X.cause i j) : Results u cold p R X := by
  intro k e done f
  let L := byCut sch k
  let P := maskP (ordered (program sch) R) L
  let Y := maskX X L
  let S := steps u cold p
  let P0 := maskP (ordered (program sch) S) L
  let Y0 := maskX (least sch S) L
  have orig : Result u p P0 Y0 e f := (canonical u cold p).2.1 k e done f
  have rd {r z n} (used : Used p r) (old : Read P0 Y0 r z n) : Read P Y r z n :=
    withSource (s := sch) (S := S) (L := L) ok (reads r used) old
  have link {i j} (edge : ServedEdge p i j) (old : Y0.cause i j) : Y.cause i j :=
    ⟨old.1,old.2.1,deps i j edge⟩
  have join {a b c} (x : Y.cause a b) (y : Y.cause b c) : Y.cause a c :=
    ⟨x.1,y.2.1,ok.causeTrans x.2.2 y.2.2⟩
  have snap := rd (.result e f) orig.snapshot
  have peer (t : Use) (hit : operand f t) := rd (.peer e t f hit) (orig.route t hit).slotRead
  have tile (w : XWord) (hit : f = .x w) :=
    rd (.tile e w) ((orig.route (.x w) (.inr ⟨w,hit,rfl⟩)).tileRead w hit)
  have saved (w : XWord) (eq : f = .x w) : Y.cause (take p e (.x w)) (store p e w) :=
    link ⟨.save e w,⟨e,.x w,w,f,.save⟩⟩
      ((orig.route (.x w) (.inr ⟨w,eq,rfl⟩)).staged w eq)
  have arg (w : XWord) (eq : f = .x w) : Y.cause (stage p e w) (emit p e f) := by
    subst f
    exact link ⟨.arg e w,⟨e,.x w,w,.x w,.arg⟩⟩ (orig.used w rfl)
  have selected (t : Use) (hit : operand f t) : Y.cause (take p e t) (emit p e f) := by
    rcases hit with plain|⟨w,eq,rfl⟩
    · exact link ⟨.scalar e t f plain,⟨e,t,0,f,.operand (nonX plain)⟩⟩
        (orig.route t (.inl plain)).selected
    exact join (saved w eq) (join (tile w eq).earlier (arg w eq))
  have compute (s : Use → Nat) (y : XWord → Nat)
      (slot : ∀ t, slotInput f t → s t = Y.readValue (take p e t))
      (via : ∀ w, f = .x w → y w = Y.readValue (stage p e w)) :
      P.writeValue (emit p e f) = Q.compute ((u.bytes e.issue.d).input e.issue.r) s y f := by
    apply orig.locality
    · intro t hit
      exact ((slot t hit).trans (peer t (.inl hit)).loaded).trans
        (orig.route t (.inl hit)).slotRead.loaded.symm
    intro w hit
    have path := orig.route (.x w) (.inr ⟨w,hit,rfl⟩)
    exact ((via w hit).trans (tile w hit).loaded).trans (path.tileRead w hit).loaded.symm
  refine ⟨snap,?_,compute _ _ (fun _ _ => rfl) (fun _ _ => rfl),compute⟩
  intro t hit
  have before := orig.route t hit
  have land := rd (.input e t.field) before.landing
  have buf := rd (.buffer e t.field) before.bufferRead
  have copied := link ⟨.input e.issue t.field,⟨e,t,0,f,.input⟩⟩ before.copied
  have posted := link ⟨.post (p.done e) t.field,⟨e,t,0,f,.post⟩⟩ before.posted
  have slot := peer t hit
  have pick := selected t hit
  refine ⟨hit,land,buf,slot,tile,snap,copied,posted,saved,arg,pick,
    land.loaded.symm,buf.loaded.symm,?_,?_⟩
  · exact fun w eq => (peer (.x w) (.inr ⟨w,eq,rfl⟩)).loaded.symm
  exact join land.earlier (join copied (join buf.earlier
    (join posted (join slot.earlier (join pick snap.earlier)))))

theorem results_iff (ok : Consistent (ordered (program sch) R) X) :
    Results u cold p R X ↔
      (∀ r, Used p r → Observes sch X r) ∧ (∀ i j, ServedEdge p i j → X.cause i j) :=
  ⟨fun out => ⟨selectedReads u cold p out,selectedEdges u cold p out⟩,
    fun h => fromObservations u cold p ok h.1 h.2⟩

#assert_proof_axioms fromObservations
#assert_proof_axioms results_iff
#print axioms results_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
