import EVRows
import EVShared

/-! Inverse observation of a physical output from a transferred prefix.
An earlier logical fetch is not a host read at that earlier clock. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000
open CommVerify.DeepEP.Normal (F)

variable {B : Launch} {v w : Pair.Trace B} {m n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q a : Posting w}
    {H : Checks a → z.source.g.E} {Y : Execution (Carrier z a) Nat}
    {X : Execution (Event p) Nat} {T : Execution (Event q) Nat}
    {i j : Event p} {e f : Carrier z a}

local notation "src0" => _root_.W2.Stream.trace u.bytes cold p
local notation "dst0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "graph0" => added z a (Join.guarded u h.cold a m) H
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {d : D} {r : R} {s : S} {t b word : Nat}

def hostAt (z : Supplied u fit h done) (a : Posting w) (x : Visit w d m) (f : F) :
    Carrier z a := .inl (DHost.sample (z.observers.host d) x.row f)

theorem targetHost (fixed0 : OnGraph z) (q a : Posting w) (x : Visit w d m) (f : F) :
    Represents z a (x.readAt q (.output f)) (hostAt z a x f) := by
  let port : Channel.Port w m := ⟨d,x,.data (.output f)⟩
  refine ⟨port.rd a,Shift.read q a port,?_⟩
  unfold hostAt
  rw [← fixed0.host d x.row f]
  exact Channel.Image.rd port

theorem recoveredCell (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T) (le : k ≤ n)
    (d : D) (r : R) (s : S) (t b : Nat) (f : F) (word : Nat) :
    Night.Cell X k d r s t b f word ↔
      (Output.keys B d r)[b]? = some (s,t) ∧
      ∃ e, Written z a H k d r b f e ∧ (graph0).writeValue e = word := by
  rw [(lift.original.cells k le).2,← s0.recorded.run.table]
  exact (rows s0.strength.fixed s0.recorded).snapshots k d r s t b f word

/-- The retained output read is identified by the target host event.
No choice of payload, RF edge or cut-specific occurrence map is an input. -/
theorem sourceGate (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T)
    (le : k ≤ n) (x : Visit w d m) (f : F) :
    (∃ i : Event p, Touch z a cold k i (hostAt z a x f)) ↔ x.clock.finish < k := by
  have represented := targetHost s0.strength.fixed q a x f
  have same := (lift.prefixViews k le).1
  have clock : byCut dst0 k (x.readAt q (.output f)) ↔ x.clock.finish < k :=
    (logicalGates x u h.cold q q.tick (.output f) k).1
  constructor
  · rintro ⟨i,hit⟩
    obtain ⟨j,on0⟩ := same.forward i hit.1
    have eq := (lift.receiver.pairs j _ _ _ ((Touch.across on0).mp hit) represented).1.mpr rfl
    exact clock.mp (eq ▸ on0.right)
  intro early
  obtain ⟨i,on0⟩ := same.backward _ (clock.mpr early)
  exact ⟨i,(Touch.across on0).mpr represented⟩

/-- A source fetch determines the correct physical write, logical output
and token for every retained read, then the (later) two readbacks. -/
structure Retrieved (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat)
    (cold : v.state 0 = Pair.initial B) (k : Nat)
    {p : Posting v} (X : Execution (Event p) Nat) (i : Event p)
    (x : Visit w d m) (f : F) : Prop where
  row : RowAt z a H Y x
  occurs : Touch z a cold k i (hostAt z a x f)
  single : ∀ j : Event p, Touch z a cold k j (hostAt z a x f) → j = i
  typed : (prefixAt u.bytes cold p k).access i = .read
  prior : X.cause (X.readsFrom i) i
  writer : Touch z a cold k (X.readsFrom i) (emitter z a x f)
  physical : Written z a H k d x.row.r (number x) f (emitter z a x f)
  word : X.readValue i = resultWord u x f
  cell : Night.Cell X k d x.row.r (originKey x).1 (originKey x).2 (number x) f (X.readValue i)
  readback : ∀ l,
    let P := maskP (added z a (Join.guarded u h.cold a m) H) (Live z a l)
    let Z := maskX Y (Live z a l)
    let store := emitter z a x f
    (EveningC.Read P Z (hostAt z a x f) store (X.readValue i) ↔ m ≤ l) ∧
    (EveningC.Read P Z (.inl (queueRead z x.row f)) store (X.readValue i) ↔ m ≤ l)

theorem retrieve (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T)
    (le : k ≤ n) (x : Visit w d m) (f : F) (hit : Touch z a cold k i (hostAt z a x f)) :
    Retrieved z a H Y cold k X i x f := by
  obtain ⟨same,obs⟩ := lift.prefixViews k le
  have fixed0 := s0.strength.fixed
  have row := rowAt fixed0 s0.recorded x
  have field := row.fields f
  have early := (sourceGate s0 lift le x f).mp ⟨i,hit⟩
  obtain ⟨j,b0⟩ := same.forward i hit.1
  have represented := targetHost fixed0 q a x f
  have eq := (lift.receiver.pairs j _ _ _ ((Touch.across b0).mp hit) represented).1.mpr rfl
  subst j
  have active : (prefixAt u.bytes cold p k).access i = .read :=
    _root_.W2.Mask.rd.mpr ⟨hit.1,b0.access.trans rfl⟩
  obtain ⟨src,value⟩ := same.reads _ _ b0 active
  have real := readLogical u h.cold x (.output f) lift.original.run
  have source : Touch z a cold k (X.readsFrom i) (emitter z a x f) := by
    apply (Touch.across src).mpr
    rw [real.source]
    let port : Channel.Port w m := ⟨d,x,.data (.output f)⟩
    exact ⟨port.wr a,Shift.write q a port,Channel.Image.wr port⟩
  have actual : X.readValue i = resultWord u x f :=
    value.trans (real.loaded.trans (fromInput u d x.row.r (originKey x).1 (originKey x).2 f))
  have store := (field.physical k (emitter z a x f)).mpr ⟨early,rfl⟩
  refine ⟨row,hit,fun j other => (obs.pairs j i _ _ other hit).1.mpr rfl,active,?_,
    source,store,actual,?_,?_⟩
  · apply (same.relations _ _ _ _ src b0).2.1.mpr
    rw [real.source]
    exact real.earlier
  · apply (recoveredCell s0 lift le _ _ _ _ _ _ _).mpr
    exact ⟨row.index,_,store,field.value.trans actual.symm⟩
  intro l P Z store0
  obtain ⟨host,queue⟩ := field.readback l store0 (X.readValue i)
  exact ⟨host.trans ⟨And.left,fun le' => ⟨le',rfl,actual⟩⟩,
    queue.trans ⟨And.left,fun le' => ⟨le',rfl,actual⟩⟩⟩

theorem fetch_iff (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T) (le : k ≤ n)
    (x : Visit w d m) (f : F) :
    x.clock.finish < k ↔ ∃ i : Event p, Retrieved z a H Y cold k X i x f := by
  rw [← sourceGate s0 lift le x f]
  exact exists_congr fun _ => ⟨retrieve s0 lift le x f,Retrieved.occurs⟩

#assert_proof_axioms targetHost
#assert_proof_axioms recoveredCell
#assert_proof_axioms sourceGate
#assert_proof_axioms retrieve
#assert_proof_axioms fetch_iff
#print axioms fetch_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
