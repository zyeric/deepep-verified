import AMHistory

/-! Preserve the dependencies feeding the logical computation, in addition
to local conflicts. These are data dependencies for the fixed M program,
not an encoding of the device graph's synchronization primitives. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution Program)
open CommVerify.DeepEP.Normal (F Use XWord Q)
open _root_.W2.Stream
open EveningC (Read)
open EveningC.SerialCut (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
variable {B : Launch} {v : Pair.Trace B}

inductive Depends (p : Posting v) : Event p → Event p → Prop
  | input (i : Issue v) (f : F) : Depends p (load p i f) (fill p i f)
  | post (x : p.Written) (f : F) : Depends p (pull p x.val f) (deposit p x f)
  | save (e : Ended v) (w : XWord) : Depends p (take p e (.x w)) (store p e w)
  | arg (e : Ended v) (w : XWord) (f : F) : Depends p (stage p e w) (emit p e f)
  | operand (e : Ended v) (t : Use) (f : F) : Depends p (take p e t) (emit p e f)

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
  (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def flow (i j : Event p) := localOrder (program sch) i j ∨ Depends p i j

theorem depTime {i j : Event p} (d : Depends p i j) : (program sch).programOrder i j := by
  cases d with
  | input => exact .inr ⟨rfl,Nat.lt_succ_self 0⟩
  | post x f =>
    have le := p.lower x.val x.property
    change EveningC.SerialCut.lt (2*x.val.start,2) (2*p.tick x.val,3)
    unfold EveningC.SerialCut.lt
    omega
  | save => exact .inr ⟨rfl,Nat.succ_pos _⟩
  | arg => exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  | operand => exact .inr ⟨rfl,Nat.succ_pos _⟩

theorem depActive {i j : Event p} (d : Depends p i j) :
    active sch i ∧ active sch j ∧ (program sch).address i ≠ (program sch).address j := by
  have pair : (sch).access i = .read ∧ (sch).access j = .write := by
    cases d with
    | input i f => exact ⟨loadActive u.bytes cold p i f,rfl⟩
    | _ => exact ⟨rfl,rfl⟩
  refine ⟨by unfold active; rw [pair.1]; decide,by unfold active; rw [pair.2]; decide,?_⟩
  cases d <;> intro eq <;> cases eq

theorem flowSub : ∀ i j, flow u cold p i j → (program sch).programOrder i j :=
  fun _ _ h => h.elim And.left (depTime u cold p)

theorem flowCover : Covers (program sch) (flow u cold p) := fun _ _ h => .inl h

theorem depsInside {i j : Event p} {k : Nat} (d : Depends p i j)
    (live : byCut sch k j) : byCut sch k i :=
  (_root_.W2.Stream.family (spans u.bytes cold p)).past k i j
    ⟨(depActive u cold p d).1,live.1,depTime u cold p d⟩ live

variable {p} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {P : Program (Event p) Place Nat}

structure Path (u : DLayout.SharedInput B) (p : Posting v) (P : Program (Event p) Place Nat)
    (X : Execution (Event p) Nat) (e : Ended v) (t : Use) (w : XWord) (f : F) : Prop where
  landing : Read P X (load p e.issue t.field) (pack p e.issue t.field) (e.issue.word u.bytes t.field)
  bufferRead : Read P X (pull p e.issue t.field) (fill p e.issue t.field) (e.issue.word u.bytes t.field)
  slotRead : Read P X (take p e t) (deposit p (p.done e) t.field) (e.issue.word u.bytes t.field)
  tileRead : Read P X (stage p e w) (store p e w) (e.issue.word u.bytes (.x w))
  snapshot : Read P X (fetch p e f) (emit p e f) (e.result u.bytes f)
  copied : X.cause (load p e.issue t.field) (fill p e.issue t.field)
  posted : X.cause (pull p e.issue t.field) (deposit p (p.done e) t.field)
  staged : X.cause (take p e (.x w)) (store p e w)
  used : X.cause (stage p e w) (emit p e f)
  arg : X.cause (take p e t) (emit p e f)
  copyValue : P.writeValue (fill p e.issue t.field) = X.readValue (load p e.issue t.field)
  sentValue : P.writeValue (deposit p (p.done e) t.field) = X.readValue (pull p e.issue t.field)
  savedValue : P.writeValue (store p e w) = X.readValue (take p e (.x w))
  computed : P.writeValue (emit p e f) = Q.compute ((u.bytes e.issue.d).input e.issue.r)
    (fun a => X.readValue (take p e a)) (fun b => X.readValue (stage p e b)) f
  ordered : X.cause (pack p e.issue t.field) (fetch p e f)

theorem cutPath {k : Nat} (ok : Consistent (ordered (prefixAt u.bytes cold p k) R) X)
    (cover : Covers (prefixAt u.bytes cold p k) X.cause)
    (deps : ∀ i j, Depends p i j → byCut sch k j → X.cause i j)
    (e : Ended v) (lt : e.last < k) (t : Use) (w : XWord) (f : F) :
    Path u p (ordered (prefixAt u.bytes cold p k) R) X e t w f := by
  have rd := cutReads u cold ok cover
  have before := Nat.lt_trans e.after lt
  obtain ⟨load0,fill0,pull0⟩ := live (n := k) u.bytes cold p e.issue t.field
  have land := rd _ (load0.mpr before)
  change Read _ X (load p e.issue t.field) (pack p e.issue t.field)
    ((sch).value (pack p e.issue t.field)) at land
  rw [loadData] at land
  have buf := rd _ (pull0.mpr before)
  have rec0 := fun a b => receiver (n := k) u.bytes cold p e a b f
  have peer := fun a => rd _ ((rec0 a w).1.mpr lt)
  have tile := fun b => rd _ ((rec0 t b).2.2.1.mpr lt)
  have snap := rd _ ((rec0 t w).2.2.2.2.mpr lt)
  have copied := deps _ _ (.input e.issue t.field) (_root_.W2.Mask.wr.mp (fill0.mpr before)).1
  have ready := _root_.W2.Stream.posted (n := k) u.bytes cold p (p.done e) t.field
  have sent := deps _ _ (.post (p.done e) t.field)
    (_root_.W2.Mask.wr.mp (ready.mpr (Nat.lt_trans (p.prior e) lt))).1
  have made := (_root_.W2.Mask.wr.mp ((rec0 t w).2.2.2.1.mpr lt)).1
  have used := deps _ _ (.operand e t f) made
  refine ⟨land,buf,peer t,tile w,snap,copied,sent,
    deps _ _ (.save e w) (_root_.W2.Mask.wr.mp ((rec0 t w).2.1.mpr lt)).1,
    deps _ _ (.arg e w f) made,used,land.loaded.symm,buf.loaded.symm,
    (peer (.x w)).loaded.symm,?_,?_⟩
  · rw [funext (fun a => (peer a).loaded),funext (fun b => (tile b).loaded)]
    rfl
  exact ok.causeTrans land.earlier (ok.causeTrans copied (ok.causeTrans buf.earlier
    (ok.causeTrans sent (ok.causeTrans (peer t).earlier (ok.causeTrans used snap.earlier)))))

def Paths (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) :=
  ∀ k, ∀ e : Ended v, e.last < k → ∀ t w f,
    Path u p (_root_.W2.Mask.program (ordered (program sch) R) (byCut sch k))
      (_root_.W2.Mask.execution X (byCut sch k)) e t w f

theorem pathsOf (run : LocalRun u cold R X) (cover : Covers (program sch) X.cause)
    (deps : ∀ i j, Depends p i j → X.cause i j) : Paths u cold R X := by
  intro k e lt t w f
  exact cutPath u cold (R := restricted R (byCut sch k)) (run.cuts k)
    (cover.mask (byCut sch k)) (fun i j d live0 =>
      ⟨depsInside u cold p d live0,live0,deps i j d⟩) e lt t w f

theorem projected (ok : Consistent (ordered (program sch) R) X)
    (required : ∀ i j, flow u cold p i j → X.cause i j) :
    LocalRun u cold R X ∧ Paths u cold R X := by
  have cover : Covers (program sch) X.cause := fun i j h => required i j (.inl h)
  have run := runOf u cold ok cover
  exact ⟨run,pathsOf u cold run cover (fun i j h => required i j (.inr h))⟩

theorem withFlow (ok : Consistent (ordered (program sch) (flow u cold p)) X) :
    LocalRun u cold (flow u cold p) X ∧ Paths u cold (flow u cold p) X :=
  projected u cold ok (fun _ _ h => ok.programOrderCausal h)

#assert_proof_axioms depTime
#assert_proof_axioms depActive
#assert_proof_axioms flowSub
#assert_proof_axioms flowCover
#assert_proof_axioms depsInside
#assert_proof_axioms cutPath
#assert_proof_axioms pathsOf
#assert_proof_axioms projected
#assert_proof_axioms withFlow
#print axioms withFlow
end Q1.Progress.Output.Dispatch.Late.Night.AM
