import DHostFrame

/-! Each variant removes exactly one premise of the completion handoff.
The same original graph remains embedded. On one specified active field
the copy may then select an older store, without changing the device
fetch, the signal RF, or any other live host copy. -/
namespace Q1.Progress.Output.DHost.Gap
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open Direct (Row Map)
open _root_.Q1.Progress.Output.DHost.Append (Node)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A} {x : Row v d n} {f : F} {old : E}

inductive Drop
  | publish
  | release
  | acquire
  | scope
  | after
  deriving DecidableEq

/-- Keep the causal order on either side of the omitted edge. -/
def left (off : Drop) : Node E → Prop
  | .keep _ => True
  | .signal => off ≠ .publish
  | .wait => off = .after
  | .copy .. => False

noncomputable def program (off : Drop) (P : Program E A Nat) (m : Map v d n E A) :
    Program (Node E) (Option A) Nat where
  access := (Append.program P m).access
  address := (Append.program P m).address
  writeValue := (Append.program P m).writeValue
  programOrder i j := Append.order P i j ∧ (left off i ↔ left off j)
  release
    | .keep i => P.release i
    | .signal => off ≠ .release
    | _ => False
  acquire
    | .keep i => P.acquire i
    | .wait => off ≠ .acquire
    | _ => False
  scopeCompatible
    | .keep i, .keep j => P.scopeCompatible i j
    | .signal, .wait => off ≠ .scope
    | _, _ => False
  initializes := (Append.program P m).initializes

def choose (m : Map v d n E A) (x : Row v d n) (f : F) (old : E) (r : R) (k : Nat) (g : F) :=
  if (r,k,g) = (x.r,x.item.row B d x.r,f) then old else m.write (.output r k g) 0

def execution (off : Drop) (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (x : Row v d n) (f : F) (old : E) : Execution (Node E) Nat where
  readsFrom
    | .copy r k g => .keep (choose m x f old r k g)
    | i => (Append.execution P X m).readsFrom i
  readValue
    | .copy r k g => P.writeValue (choose m x f old r k g)
    | i => (Append.execution P X m).readValue i
  coherence := Append.co X
  cause i j := Append.cause X i j ∧ (left off i ↔ left off j)

structure Alternative (P : Program E A Nat) (m : Map v d n E A)
    (x : Row v d n) (f : F) (old : E) : Prop where
  write : P.access old = .write
  store : P.address old = m.addr (Direct.cell x (.output f))
  different : old ≠ m.writer x (.output f)

theorem prior (h : Inventory P X m) (alt : Alternative P m x f old) :
    X.coherence old (m.writer x (.output f)) :=
  (h.cover x f old alt.write alt.store).resolve_left alt.different

theorem chosen (h : Inventory P X m) (x : Row v d n) (f : F) (old : E)
    (wr : P.access old = .write) (loc : P.address old = m.addr (Direct.cell x (.output f)))
    {r k} (g : F) (live : Append.Live v d n r k) :
    P.access (choose m x f old r k g) = .write ∧
    P.address (choose m x f old r k g) = m.addr (.output r k g) := by
  unfold choose
  split
  · rename_i eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨wr,loc⟩
  · obtain ⟨e,hit,rfl⟩ := live
    exact ⟨h.write ⟨r,e,hit⟩ g,h.store ⟨r,e,hit⟩ g⟩

theorem oneDrop (off : Drop) (P : Program E A Nat) (m : Map v d n E A)
    (i : E) (r k g) :
    let p := program off P m
    (p.programOrder (.keep i) .signal ↔ off ≠ .publish) ∧
    (p.release .signal ↔ off ≠ .release) ∧
    (p.acquire .wait ↔ off ≠ .acquire) ∧
    (p.scopeCompatible .signal .wait ↔ off ≠ .scope) ∧
    (p.programOrder .wait (.copy r k g) ↔ off ≠ .after) := by
  refine ⟨?_,Iff.rfl,Iff.rfl,Iff.rfl,?_⟩
  · change (True ∧ (True ↔ off ≠ .publish)) ↔ off ≠ .publish
    simp
  · change (True ∧ (off = .after ↔ False)) ↔ off ≠ .after
    simp

theorem retained (off : Drop) (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (x : Row v d n) (f : F) (old i j : E) :
    let p := program off P m
    let g := execution off P X m x f old
    p.access (.keep i) = P.access i ∧ p.address (.keep i) = some (P.address i) ∧
    p.writeValue (.keep i) = P.writeValue i ∧
    (p.initializes (.keep i) ↔ P.initializes i) ∧
    (p.release (.keep i) ↔ P.release i) ∧ (p.acquire (.keep i) ↔ P.acquire i) ∧
    (p.scopeCompatible (.keep i) (.keep j) ↔ P.scopeCompatible i j) ∧
    (p.programOrder (.keep i) (.keep j) ↔ P.programOrder i j) ∧
    g.readsFrom (.keep i) = .keep (X.readsFrom i) ∧ g.readValue (.keep i) = X.readValue i ∧
    (g.coherence (.keep i) (.keep j) ↔ X.coherence i j) ∧
    (g.cause (.keep i) (.keep j) ↔ X.cause i j) :=
  ⟨rfl,rfl,rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,⟨And.left,fun h => ⟨h,Iff.rfl⟩⟩,
    rfl,rfl,Iff.rfl,⟨And.left,fun h => ⟨h,Iff.rfl⟩⟩⟩

theorem sync (off : Drop) (r : off ≠ .release) (a : off ≠ .acquire) (s : off ≠ .scope) :
    off ≠ .publish ↔ off = .after := by
  cases off <;> simp_all

theorem acyclic (off : Drop) (h : Inventory P X m) (x : Row v d n) (f : F) (old : E)
    {i j : Node E} (edge : (execution off P X m x f old).cause i j) :
    ¬ Communication (program off P m) (execution off P X m x f old) j i := by
  intro comm
  apply (Append.consistent h).noCommunicationCycle (a := i) (b := j) edge.1
  cases comm with
  | readsFrom rd =>
    cases i with
    | keep e => exact .readsFrom (r := Node.keep e) rd
    | signal => contradiction
    | wait => exact .readsFrom (r := (Node.wait : Node E)) rd
    | copy => exact False.elim edge.1
  | fromRead rd co =>
    cases j with
    | keep e => exact .fromRead (r := Node.keep e) rd co
    | signal => contradiction
    | wait => exact .fromRead (r := (Node.wait : Node E)) rd co
    | copy =>
      obtain ⟨_,_,_,rfl,_⟩ := Append.oldCo co
      exact False.elim (edge.2.mp True.intro)

set_option maxHeartbeats 800000 in
theorem consistentOf (off : Drop) (h : Inventory P X m) (x : Row v d n) (f : F) (old : E)
    (wr : P.access old = .write) (loc : P.address old = m.addr (Direct.cell x (.output f))) :
    Consistent (program off P m) (execution off P X m x f old) where
  rfIsWrite := by
    intro i rd
    cases i with
    | keep e => exact h.ok.rfIsWrite (r := e) rd
    | signal => contradiction
    | wait => rfl
    | copy r k g => exact (chosen h x f old wr loc g ((Append.live P m r k g).mp rd)).1
  rfSameAddress := by
    intro i rd
    cases i with
    | keep e => exact congrArg some (h.ok.rfSameAddress (r := e) rd)
    | signal => contradiction
    | wait => rfl
    | copy r k g => exact congrArg some (chosen h x f old wr loc g ((Append.live P m r k g).mp rd)).2
  valueAgreement := by
    intro i rd
    cases i with
    | keep e => exact h.ok.valueAgreement (r := e) rd
    | signal => contradiction
    | wait | copy => rfl
  programOrderCausal := fun po => ⟨Append.causal h.ok po.1,po.2⟩
  directSyncCausal := by
    intro i rd rel acq scope
    cases i with
    | keep e => exact ⟨h.ok.directSyncCausal (r := e) rd rel acq scope,Iff.rfl⟩
    | signal | copy => exact False.elim acq
    | wait => exact ⟨True.intro,sync off rel acq scope⟩
  causeTrans := fun u w => ⟨Append.trans h.ok u.1 w.1,u.2.trans w.2⟩
  causeIrrefl := fun i bad => (Append.consistent h).causeIrrefl i bad.1
  coherenceTyped := (Append.consistent h).coherenceTyped
  coherenceTrans := (Append.consistent h).coherenceTrans
  coherenceIrrefl := (Append.consistent h).coherenceIrrefl
  coherenceTotal := (Append.consistent h).coherenceTotal
  causalWritesCoherent := fun wi wj loc e => (Append.consistent h).causalWritesCoherent wi wj loc e.1
  initializationCoherent := (Append.consistent h).initializationCoherent
  noCommunicationCycle := fun e => acyclic off h x f old e

theorem consistent (off : Drop) (h : Inventory P X m) (alt : Alternative P m x f old) :
    Consistent (program off P m) (execution off P X m x f old) :=
  consistentOf off h x f old alt.write alt.store

#assert_proof_axioms prior
#assert_proof_axioms chosen
#assert_proof_axioms oneDrop
#assert_proof_axioms retained
#assert_proof_axioms sync
#assert_proof_axioms acyclic
#assert_proof_axioms consistentOf
#assert_proof_axioms consistent
#print axioms prior
#print axioms chosen
#print axioms oneDrop
#print axioms retained
#print axioms sync
#print axioms acyclic
#print axioms consistentOf
#print axioms consistent
end Q1.Progress.Output.DHost.Gap
