import AMMissing

/-! A path is requested only for a finished ticket. Distinguish the
exact demand of those paths from the presentation of the entire flow
graph, which can also contain input or post edges of open tickets. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.EventGraph (Consistent Execution Program)
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC.SerialCut (program)
open EveningC (Read)
open _root_.W2.Stream (Event Posting Ended Place load fill pull deposit take store stage emit
  byCut prefixAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A : Type} {P : Program E A Nat} {Y : Execution E Nat}
    {R : E → E → Prop} {r z : E} {n : Nat}

theorem readBack (cover : Covers P Y.cause) (h : Read P (liftSerial P Y) r z n) :
    Read (ordered P R) Y r z n :=
  ⟨h.read,h.write,h.same,cover _ _ ⟨h.earlier,h.same,.inl ⟨h.write,.inl h.read⟩⟩,
    h.source,h.loaded,h.stored⟩
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {P : Program (Event p) Place Nat}
    {X : Execution (Event p) Nat} {i j : Event p}
    {e : Ended v} {t : Use} {w : XWord} {f : F}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

inductive Need (p : Posting v) (e : Ended v) (t : Use) (w : XWord) (f : F) : Event p → Event p → Prop
  | input : Need p e t w f (load p e.issue t.field) (fill p e.issue t.field)
  | post : Need p e t w f (pull p e.issue t.field) (deposit p (p.done e) t.field)
  | save : Need p e t w f (take p e (.x w)) (store p e w)
  | arg : Need p e t w f (stage p e w) (emit p e f)
  | operand (plain : NonX t) : Need p e t w f (take p e t) (emit p e f)

def Demand (i j : Event p) := ∃ e t w f, Need p e t w f i j

theorem needKey (h : Need p e t w f i j) :
    Depends p i j ∧ essential u cold p i j := by
  cases h with
  | input => exact ⟨.input e.issue t.field,essential_input u cold p e.issue t.field⟩
  | post => exact ⟨.post (p.done e) t.field,essential_post u cold p (p.done e) t.field⟩
  | save => exact ⟨.save e w,essential_save u cold p e w⟩
  | arg => exact ⟨.arg e w f,essential_arg u cold p e w f⟩
  | operand plain => exact ⟨.operand e t f,essential_operand u cold p e t f plain⟩

theorem needCause (h : Need p e t w f i j) (path : Path u p P X e t w f) :
    X.cause i j := by
  cases h with
  | input => exact path.copied
  | post => exact path.posted
  | save => exact path.staged
  | arg => exact path.used
  | operand => exact path.arg

theorem must (h : Paths u cold R X) (d : Demand p i j) : X.cause i j := by
  obtain ⟨q,a,b,c,req⟩ := d
  exact (needCause u p req (h (q.last+1) q (Nat.lt_succ_self _) a b c)).2.2

theorem back (ok : Consistent (ordered P R) X) (cover : Covers P X.cause)
    (path : Path u p P (liftSerial P X) e t w f)
    (copied : X.cause (load p e.issue t.field) (fill p e.issue t.field))
    (posted : X.cause (pull p e.issue t.field) (deposit p (p.done e) t.field))
    (saved : X.cause (take p e (.x w)) (store p e w))
    (used : X.cause (stage p e w) (emit p e f))
    (arg : X.cause (take p e t) (emit p e f)) :
    Path u p (ordered P R) X e t w f := by
  have land := readBack (R := R) cover path.landing
  have buf := readBack (R := R) cover path.bufferRead
  have slot := readBack (R := R) cover path.slotRead
  have snap := readBack (R := R) cover path.snapshot
  refine ⟨land,buf,slot,readBack cover path.tileRead,snap,copied,posted,saved,used,arg,
    path.copyValue,path.sentValue,path.savedValue,path.computed,?_⟩
  exact ok.causeTrans land.earlier (ok.causeTrans copied (ok.causeTrans buf.earlier
    (ok.causeTrans posted (ok.causeTrans slot.earlier (ok.causeTrans arg snap.earlier)))))

theorem allOperands (ok : Consistent (ordered (program sch) R) X)
    (cover : Covers (program sch) X.cause)
    (want : ∀ a b, Demand p a b → X.cause a b)
    (e : Ended v) (t : Use) (w : XWord) (f : F) : X.cause (take p e t) (emit p e f) := by
  by_cases fast : ∃ a, t = .x a
  · obtain ⟨a,rfl⟩ := fast
    have key := (basis_source (i := store p e a) (j := stage p e a)
      (_root_.W2.Stream.spans u.bytes cold p) rfl).mpr rfl
    exact ok.causeTrans (want _ _ ⟨e,.x a,a,f,.save⟩)
      (ok.causeTrans (cover _ _ key.1) (want _ _ ⟨e,.x a,a,f,.arg⟩))
  exact want _ _ ⟨e,t,w,f,.operand (fun a eq => fast ⟨a,eq⟩)⟩

theorem demanded (ok : Consistent (ordered (program sch) R) X)
    (cover : Covers (program sch) X.cause)
    (want : ∀ a b, Demand p a b → X.cause a b) : Paths u cold R X := by
  have run := runOf u cold ok cover
  intro k e done t w f
  let L := byCut sch k
  let S := restricted R L
  let Q := prefixAt u.bytes cold p k
  let Y := maskX X L
  have valid : Consistent (ordered Q S) Y := run.cuts k
  have cov : Covers Q Y.cause := cover.mask L
  have serial : Consistent Q (liftSerial Q Y) :=
    restore_cause ((Clocked.serial sch).mask L) cov valid
  have h : Path u p Q (liftSerial Q Y) e t w f :=
    cutPath u cold (k := k) (R := Q.programOrder) (X := liftSerial Q Y) serial
      (fun _ _ edge => edge.1)
      (fun _ _ d top => ⟨depsInside u cold p d top,top,depTime u cold p d⟩) e done t w f
  apply back u p valid cov h
  · exact ⟨h.copied.1,h.copied.2.1,want _ _ ⟨e,t,w,f,.input⟩⟩
  · exact ⟨h.posted.1,h.posted.2.1,want _ _ ⟨e,t,w,f,.post⟩⟩
  · exact ⟨h.staged.1,h.staged.2.1,want _ _ ⟨e,t,w,f,.save⟩⟩
  · exact ⟨h.used.1,h.used.2.1,want _ _ ⟨e,t,w,f,.arg⟩⟩
  exact ⟨h.arg.1,h.arg.2.1,allOperands u cold p ok cover want e t w f⟩

theorem paths_iff (ok : Consistent (ordered (program sch) R) X)
    (cover : Covers (program sch) X.cause) :
    Paths u cold R X ↔ ∀ a b, Demand p a b → X.cause a b :=
  ⟨fun done _ _ req => must u cold p done req,demanded u cold p ok cover⟩

theorem universalPaths (sub : ∀ i j, R i j → flow u cold p i j)
    (keys : ∀ i j, basis (program sch) i j → R i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Paths u cold R Y) ↔
    ∀ i j, Demand p i j → R i j := by
  constructor
  · intro all i j req
    have ok := anyLeast (_root_.W2.Stream.spans u.bytes cold p) (chronological u cold p sub)
    have path : Chain R i j := must u cold p (all _ ok) req
    obtain ⟨e,t,w,f,edge⟩ := req
    have h := needKey u cold p edge
    exact direct u cold p h.1 h.2.2 R sub path
  intro kept Y ok
  have cov := basis_cause (Clocked.serial sch) (trace_ranked u.bytes cold p) keys ok
  exact demanded u cold p ok cov (fun a b d => ok.programOrderCausal (kept a b d))

#assert_proof_axioms readBack
#assert_proof_axioms needKey
#assert_proof_axioms needCause
#assert_proof_axioms must
#assert_proof_axioms back
#assert_proof_axioms allOperands
#assert_proof_axioms demanded
#assert_proof_axioms paths_iff
#assert_proof_axioms universalPaths
#print axioms universalPaths
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
