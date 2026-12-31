import EVSourceWhole

/-! Orientation of coherence and communication in the native witness.
The byte-plane cells have rank zero. Their execution specifies RF and
coherence while leaving local cause empty. All other components admit
both orientations, including queue initialization and both host layers. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal (Q F)
open Q1.Progress.Evening (Provider)
open Entrance
open Reference (Parts Component)
open W2PO (Trim Hull)
open DHost.Append (Node)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}

/-- Only the access map is needed.  Changing the PO in an overlay
therefore leaves this property definitionally unchanged. -/
structure IndexedOrder {E : Type} (access : E → Access) (X : Execution E Nat)
    (level : E → Nat) : Prop where
  co : ∀ i j, 0 < level j → X.coherence i j → X.cause i j
  rf : ∀ r, 0 < level r → access r = .read → X.cause (X.readsFrom r) r
  fr : ∀ r w, 0 < level w → access r = .read → X.coherence (X.readsFrom r) w → X.cause r w
  target : ∀ i j, X.cause i j → 0 < level j

abbrev AtLevel (g : Graph) (level : g.E → Nat) := IndexedOrder g.p.access g.x level

theorem assembled {I : Type} (family : I → Graph) (level : Union.E family → Nat)
    (each : ∀ k, AtLevel (family k) (fun i => level ⟨k,i⟩)) :
    AtLevel (Union.graph family (fun _ => 0)) level := by
  constructor
  · intro i j pos co
    cases co with
    | @both k a b h => exact .inr (.both ((each k).co a b pos h))
  · rintro ⟨k,r⟩ pos rd
    exact .inr (.both ((each k).rf r pos rd))
  · rintro ⟨k,r⟩ w pos rd co
    change Union.Same family (fun i => (family i).x.coherence)
      ⟨k,(family k).x.readsFrom r⟩ w at co
    cases co with
    | both h => exact .inr (.both ((each k).fr r _ pos rd h))
  · rintro _ _ (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both k a b h => exact (each k).target a b h

theorem trimmed {g : Graph} {p : Order g} (t : Trim p) {level : g.E → Nat}
    (base : AtLevel g level) (added : ∀ i j, t.edge i j → 0 < level j) :
    AtLevel t.graph level := by
  refine ⟨fun i j h co => .keep (base.co i j h co),
    fun i h rd => .keep (base.rf i h rd),
    fun i j h rd co => .keep (base.fr i j h rd co),?_⟩
  exact fun _ _ => Hull.least (fun _ j => 0 < level j) base.target added
    (fun _ _ _ _ after => after)

theorem referenceOrder {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    (ok : EveningC.SerialCut.Valid s) :
    IndexedOrder s.access (EveningC.SerialCut.execution s) (fun _ => 1) := by
  refine ⟨fun _ _ _ co => co.2.2.2,fun i _ rd => (ok.reads i rd).supply,?_,
    fun _ _ _ => Nat.zero_lt_succ _⟩
  intro r w _ rd co
  have span := ok.reads r rd
  rcases span.separated w co.2.1 (co.2.2.1.symm.trans span.alias) with eq | earlier | later
  · subst w
    exact False.elim (EveningC.SerialCut.irrefl _ co.2.2.2)
  · exact False.elim (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans earlier co.2.2.2))
  · exact later

theorem queueOrder {q : Q} {valid : q.Valid} (t : Q.Plan valid)
    (inp : CommVerify.DeepEP.Normal.Input) (values : Q.Values q) :
    IndexedOrder Q.access (t.serial inp values) (fun _ => 2) :=
  ⟨fun _ _ _ co => co.2.2.2,fun r _ rd => (t.basic (r := r) rd).2.2,
    fun r w _ rd co => t.latest (r := r) (b := w) rd co.2.1 co.2.2.1 co.2.2.2,
    fun _ _ _ => Nat.zero_lt_succ _⟩

section Host
variable {g : Graph} {d : D} {m : Direct.Map v d n g.E g.A}
    (p : Order g) (inv : DHost.Inventory g.p g.x m)

private theorem uncapped {a : Nat} (h : 0 < min a 2) : 0 < a :=
  Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)

/-- A fresh signal/acknowledgment pair is ordered directly. Host copies
read maximal output writes, so they introduce no outgoing from-read. -/
theorem hostOrder (base : AtLevel g p.level) :
    AtLevel (DHost.Append.graph g inv) (W2.Full.nextLevel p) := by
  constructor
  · intro i j pos co
    obtain ⟨u,w,rfl,rfl,old⟩ := DHost.Append.oldCo co
    exact base.co u w (uncapped pos) old
  · intro i pos rd
    cases i with
    | keep a => exact base.rf a (uncapped pos) rd
    | signal => contradiction
    | wait | copy => exact True.intro
  · intro i j pos rd co
    obtain ⟨u,w,eq,rfl,old⟩ := DHost.Append.oldCo co
    cases i with
    | keep e =>
      change Node.keep (g.x.readsFrom e) = Node.keep u at eq
      cases Node.keep.inj eq
      exact base.fr e w (uncapped pos) rd old
    | signal | wait => contradiction
    | copy r k f =>
      obtain ⟨a,hit,rfl⟩ := (DHost.Append.live g.p m r k f).mp rd
      change Node.keep (m.write (.output r (a.row B d r) f) 0) = Node.keep u at eq
      cases Node.keep.inj eq
      exact False.elim (DHost.Append.maximal inv ⟨r,a,hit⟩ f w old)
  · intro i j edge
    cases j with
    | keep b =>
      cases i with
      | keep a =>
        have pos := base.target a b edge
        change 0 < min (p.level b) 2
        omega
      | _ => exact False.elim edge
    | _ => exact (by decide : 0 < 2)

def liftLabel {A : Type} (tag : A → Nat) : Option A → Nat
  | some a => min (tag a) 2
  | none => 2

/-- The output default for an inactive host cell is included. -/
theorem hostLabel (tag : g.A → Nat) (base : ∀ i, tag (g.p.address i) = p.level i)
    (outputs : ∀ r k f, tag (m.addr (.output r k f)) = 2) :
    ∀ i, liftLabel tag ((DHost.Append.graph g inv).p.address i) = W2.Full.nextLevel p i := by
  intro i
  cases i with
  | keep i => exact congrArg (fun n => min n 2) (base i)
  | signal | wait => rfl
  | copy r k f =>
    change min (tag (m.addr (.output r k f))) 2 = 2
    exact congrArg (fun n => min n 2) (outputs r k f)
end Host

section Native
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "rank0" => W2.Full.rank fit h done cells0
local notation "b0" => channels u h done fit
local notation "product0" => W2PO.Sparse.product fit h done cells0
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "base0" => W2PO.Sparse.front b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "br0" => W2PO.Sparse.bridge (InPlace.view base0 size0) cells0
local notation "frame0" => W2.Full.framed fit h done cells0
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "norm0" => Original.normalized b0 (Entrance.run b0) (standard b0)
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1
local notation "sparse0" => W2PO.Sparse.sparse norm0
local notation "ceil0" => W2.Full.ceilings norm0
local notation "once0" => W2.Full.extend ceil0 first0
local notation "both0" => W2.Full.extend once0 last0
local notation "raw0" => W2.Full.rawOrder fit h done cells0

def Exposed (e : (model0).source.g.E) : Prop := 0 < (rank0).level e

theorem rawOrder : AtLevel (W2PO.Sparse.raw parts0) (ceil0).level := by
  apply assembled (Parts.family parts0)
  intro component
  cases component with
  | ingress d c s =>
    have void : ¬ 0 < 0 := Nat.lt_irrefl _
    exact ⟨fun _ _ pos => False.elim (void pos),fun _ pos => False.elim (void pos),
      fun _ _ pos => False.elim (void pos),
      fun a b edge => False.elim (SourceNative.ingressEmpty u fit h done d c s a b edge)⟩
  | queue d c r =>
    have same := (Original.keep (Original.packing b0 d c)
      (((Entrance.run b0) d).run c)).2.2
    change IndexedOrder Q.access
      ((Original.changePack (Original.packing b0 d c) (((Entrance.run b0) d).run c)).e r)
      (fun _ => 2)
    rw [same]
    exact queueOrder (SourceNative.clockOf u fit h done d c r)
      (((b0 d).plan.packed c).input r)
      (Output.Evening.Model.values ((b0 d).plan.packed c) r (fun _ => 0))

theorem sparseOrder : AtLevel (sparse0).graph (ceil0).level := by
  apply trimmed sparse0 (rawOrder u fit h done)
  rintro _ _ ⟨d,r,j,byte,f,rfl,rfl⟩
  exact (by decide : 0 < 2)

theorem shellOrder : AtLevel shell0 (both0).level :=
  hostOrder once0 last0 (hostOrder ceil0 first0 (sparseOrder u fit h done))

theorem combinedOrder : AtLevel (Collate.graph shell0 (cells0).g) (raw0).level := by
  apply assembled (Collate.pair shell0 (cells0).g)
  intro component
  cases component with
  | false => exact shellOrder u fit h done
  | true => exact referenceOrder (EveningC.Reference.valid h.cold (fun d => u.bytes d) n)

theorem productOrder : AtLevel (product0).source.g (rank0).level := by
  have marked := combinedOrder u fit h done
  have inc := W2.Full.ranks fit h done cells0
  have dest : ∀ i j, (br0).edge i j → 0 < (raw0).level j := by
    intro i j edge
    refine Nat.lt_of_lt_of_le ?_ (inc i j edge)
    obtain ⟨d,x,t,f,used,rfl,rfl⟩ := edge
    exact (by decide : 0 < 1)
  exact trimmed br0 marked dest

theorem nativeOrder : AtLevel (model0).source.g (rank0).level := by
  have base := productOrder u fit h done
  apply trimmed frame0 base
  intro i j edge
  rcases (frame0).bounded edge with old | lt
  · exact base.target i j old
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt

/-- Rank zero is precisely the ingress case. There is no causal edge
ending there. Both native communication orientations require only the
destination to have positive rank. -/
theorem nativeSerial :
    let s := (W2.Rise.model u fit h done).source.g
    (∀ i j, Exposed u fit h done j → s.x.coherence i j → s.x.cause i j) ∧
    (∀ i j, Exposed u fit h done i → Exposed u fit h done j →
      Communication s.p s.x i j → s.x.cause i j) := by
  have order := nativeOrder u fit h done
  refine ⟨order.co,?_⟩
  intro i j _ pos comm
  cases comm with
  | readsFrom rd => exact order.rf _ pos rd
  | fromRead rd co => exact order.fr _ _ pos rd co

theorem nativeExact :
    let s := (model0).source.g
    (∀ i j, s.x.coherence i j → (s.x.cause i j ↔ Exposed u fit h done j)) ∧
    (∀ i j, Communication s.p s.x i j → (s.x.cause i j ↔ Exposed u fit h done j)) := by
  have order := nativeOrder u fit h done
  refine ⟨fun i j co => ⟨order.target i j,fun pos => order.co i j pos co⟩,?_⟩
  intro i j comm
  refine ⟨order.target i j,?_⟩
  intro pos
  cases comm with
  | readsFrom rd => exact order.rf _ pos rd
  | fromRead rd co => exact order.fr _ _ pos rd co

/-- The predicate is an exact structural test, including inactive
events. It excludes only the original byte-plane summands. -/
theorem unexposed (e : (model0).source.g.E) :
    ¬ Exposed u fit h done e ↔
    ∃ d c s, ∃ a : (Parts.family parts0 (.ingress d c s)).E,
      e = SourceNative.putBack u fit h done ⟨.ingress d c s,a⟩ := by
  constructor
  · intro excluded
    obtain ⟨tag,i⟩ := e
    cases tag with
    | true => exact False.elim (excluded (by decide : 0 < 1))
    | false =>
      cases i with
      | keep j =>
        cases j with
        | keep old =>
          obtain ⟨component,a⟩ := old
          cases component with
          | ingress d c s => exact ⟨d,c,s,a,rfl⟩
          | queue => exact False.elim (excluded (by decide : 0 < 2))
        | _ => exact False.elim (excluded (by decide : 0 < 2))
      | _ => exact False.elim (excluded (by decide : 0 < 2))
  rintro ⟨d,c,s,a,rfl⟩
  exact Nat.lt_irrefl 0

noncomputable def byteLabel (a : (sparse0).graph.A) : Nat := Reference.level a.1 * 2

local notation "tag0" => byteLabel u fit h done

theorem outputLabel (d : D) (r : R) (k : Nat) (f : F) :
    tag0 ((((initial0).port d).capture.map v n d).addr (.output r k f)) = 2 := by
  change tag0 ((W2PO.Sparse.capture norm0 d).address v n d (.output r k f)) = 2
  simp only [Capture.address]
  split <;> rfl

theorem shellLabel :
    ∀ i, liftLabel (liftLabel tag0) ((shell0).p.address i) = (both0).level i := by
  have front := hostLabel ceil0 first0 tag0 (fun i => rfl) (outputLabel u fit h done 0)
  refine hostLabel once0 last0 (liftLabel tag0) front ?_
  intro r k f
  change liftLabel tag0
    ((((DeviceView.add end0 initial0 0).port 1).capture.map v n 1).addr (.output r k f)) = 2
  rw [DeviceView.remap end0 initial0 0 1]
  exact congrArg (fun n => min n 2) (outputLabel u fit h done 1 r k f)

private theorem pairLevels {g : Graph} (p : Order g) (a : Graph)
    (tag : g.A → Nat) (label : ∀ i, tag (g.p.address i) = p.level i)
    (i j : (Collate.graph g a).E)
    (eq : (Collate.graph g a).p.address i = (Collate.graph g a).p.address j) :
    W2.Full.combineLevel a p i = W2.Full.combineLevel a p j := by
  obtain ⟨b,x⟩ := i
  obtain ⟨c,y⟩ := j
  have id0 : b = c := congrArg (fun z : Union.A (Collate.pair g a) => z.1) eq
  subst c
  cases b with
  | true => rfl
  | false =>
    have loc : g.p.address x = g.p.address y := eq_of_heq (Sigma.mk.inj eq).2
    exact (label x).symm.trans ((congrArg tag loc).trans (label y))

/-- Same-address closure also covers inactive copies and their fallback
queue address, not just copies that received a value. -/
theorem exposedAddress :
    let s := (model0).source.g
    ∀ i j, s.p.address i = s.p.address j →
      (Exposed u fit h done i ↔ Exposed u fit h done j) := by
  intro s i j eq
  have levels : (rank0).level i = (rank0).level j :=
    pairLevels both0 (cells0).g (liftLabel (liftLabel tag0)) (shellLabel u fit h done) i j eq
  change 0 < (rank0).level i ↔ 0 < (rank0).level j
  rw [levels]

end Native

#assert_proof_axioms assembled
#assert_proof_axioms trimmed
#assert_proof_axioms referenceOrder
#assert_proof_axioms queueOrder
#assert_proof_axioms uncapped
#assert_proof_axioms hostOrder
#assert_proof_axioms hostLabel
#assert_proof_axioms rawOrder
#assert_proof_axioms sparseOrder
#assert_proof_axioms shellOrder
#assert_proof_axioms combinedOrder
#assert_proof_axioms productOrder
#assert_proof_axioms nativeOrder
#assert_proof_axioms nativeSerial
#assert_proof_axioms nativeExact
#assert_proof_axioms unexposed
#assert_proof_axioms outputLabel
#assert_proof_axioms shellLabel
#assert_proof_axioms pairLevels
#assert_proof_axioms exposedAddress
#print axioms nativeSerial
#print axioms exposedAddress
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
