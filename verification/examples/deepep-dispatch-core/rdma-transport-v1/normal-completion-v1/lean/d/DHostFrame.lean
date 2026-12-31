import DHost

/-! A logical completion extension for a supplied event graph. Existing
events keep all their observations and orders. The new signal has a
private address and follows the old work. A successful acquire precedes
each separate dense-row copy. This is an explicit strengthening, not a
lowering of a CUDA synchronization primitive. -/
namespace Q1.Progress.Output.DHost.Append
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open Direct (Row Map)
open scoped Classical

inductive Node (E : Type)
  | keep (i : E)
  | signal
  | wait
  | copy (r : R) (k : Nat) (f : F)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A}

abbrev host (E : Type) : Host (Node E) := Node.copy

def mapping (m : Map v d n E A) : Map v d n (Node E) (Option A) where
  addr z := some (m.addr z)
  write z q := .keep (m.write z q)
  read x t := .keep (m.read x t)

/-- Empty queues and unconsumed holes cause no host access. -/
def Live (v : Pair.Trace B) (d : D) (n : Nat) (r : R) (k : Nat) :=
  ∃ e, Actual v d r n e ∧ e.row B d r = k

noncomputable def access (v : Pair.Trace B) (d : D) (n : Nat)
    (P : Program E A Nat) : Node E → Access
  | .keep i => P.access i
  | .signal => .write
  | .wait => .read
  | .copy r k _ => if Live v d n r k then .read else .other

def order (P : Program E A Nat) : Node E → Node E → Prop
  | .keep i, .keep j => P.programOrder i j
  | .keep _, .signal => True
  | .wait, .copy .. => True
  | _, _ => False

noncomputable def program (P : Program E A Nat) (m : Map v d n E A) :
    Program (Node E) (Option A) Nat where
  access := access v d n P
  address
    | .keep i => some (P.address i)
    | .signal | .wait => none
    | .copy r k f => some (m.addr (.output r k f))
  writeValue
    | .keep i => P.writeValue i
    | .signal => 1
    | _ => 0
  programOrder := order P
  release
    | .keep i => P.release i
    | .signal => True
    | _ => False
  acquire
    | .keep i => P.acquire i
    | .wait => True
    | _ => False
  scopeCompatible
    | .keep i, .keep j => P.scopeCompatible i j
    | .signal, .wait => True
    | _, _ => False
  initializes
    | .keep i => P.initializes i
    | _ => False

def cause (X : Execution E Nat) : Node E → Node E → Prop
  | .keep i, .keep j => X.cause i j
  | .keep _, .signal | .keep _, .wait | .keep _, .copy .. => True
  | .signal, .wait | .signal, .copy .. | .wait, .copy .. => True
  | _, _ => False

def co (X : Execution E Nat) : Node E → Node E → Prop
  | .keep i, .keep j => X.coherence i j
  | _, _ => False

/-- This *witness* copies the final store of a live cell. The theorem
for an arbitrary observation is DHost.current, which assumes no RF. -/
def execution (P : Program E A Nat) (X : Execution E Nat) (m : Map v d n E A) :
    Execution (Node E) Nat where
  readsFrom
    | .keep i => .keep (X.readsFrom i)
    | .signal | .wait => .signal
    | .copy r k f => .keep (m.write (.output r k f) 0)
  readValue
    | .keep i => X.readValue i
    | .signal => 0
    | .wait => 1
    | .copy r k f => P.writeValue (m.write (.output r k f) 0)
  coherence := co X
  cause := cause X

/-- The embedding is literal, including failed reads and the whole
old candidate order. No other native trace, cut or execution is chosen. -/
theorem retains (P : Program E A Nat) (X : Execution E Nat) (m : Map v d n E A)
    (i j : E) :
    let p := program P m
    let g := execution P X m
    p.access (.keep i) = P.access i ∧ p.address (.keep i) = some (P.address i) ∧
    p.writeValue (.keep i) = P.writeValue i ∧
    (p.initializes (.keep i) ↔ P.initializes i) ∧
    (p.release (.keep i) ↔ P.release i) ∧ (p.acquire (.keep i) ↔ P.acquire i) ∧
    (p.scopeCompatible (.keep i) (.keep j) ↔ P.scopeCompatible i j) ∧
    (p.programOrder (.keep i) (.keep j) ↔ P.programOrder i j) ∧
    g.readsFrom (.keep i) = .keep (X.readsFrom i) ∧ g.readValue (.keep i) = X.readValue i ∧
    (g.coherence (.keep i) (.keep j) ↔ X.coherence i j) ∧
    (g.cause (.keep i) (.keep j) ↔ X.cause i j) :=
  ⟨rfl,rfl,rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,rfl,rfl,Iff.rfl,Iff.rfl⟩

theorem live (P : Program E A Nat) (m : Map v d n E A) (r k f) :
    (program P m).access (host E r k f) = .read ↔ Live v d n r k := by
  change (if Live v d n r k then Access.read else Access.other) = .read ↔ _
  by_cases h : Live v d n r k <;> simp [h]

theorem occupied (P : Program E A Nat) (m : Map v d n E A)
    (cold : v.state 0 = Pair.initial B) (done : Done v n) (r k f) :
    (program P m).access (host E r k f) = .read ↔ k < (keys B d r).length := by
  rw [live,(result cold done d r).rows]
  constructor
  · rintro ⟨e,hit,eq⟩
    exact ⟨e,hit,eq,fun _ h loc => h.byRow hit (loc.trans eq.symm)⟩
  · rintro ⟨e,hit,eq,_⟩
    exact ⟨e,hit,eq⟩

theorem writer {i : Node E} (wr : (program P m).access i = .write) :
    i = .signal ∨ ∃ a, i = .keep a ∧ P.access a = .write := by
  cases i with
  | keep e => exact .inr ⟨e,rfl,wr⟩
  | signal => exact .inl rfl
  | wait => contradiction
  | copy r k f =>
    change (if Live v d n r k then Access.read else Access.other) = .write at wr
    split at wr <;> contradiction

theorem conflicts {i j : Node E} (wi : (program P m).access i = .write)
    (wj : (program P m).access j = .write)
    (loc : (program P m).address i = (program P m).address j) :
    (i = .signal ∧ j = .signal) ∨ ∃ a b, i = .keep a ∧ j = .keep b ∧
      P.access a = .write ∧ P.access b = .write ∧ P.address a = P.address b := by
  rcases writer wi with rfl|⟨a,rfl,wa⟩ <;> rcases writer wj with rfl|⟨b,rfl,wb⟩
  · exact .inl ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  · exact .inr ⟨a,b,rfl,rfl,wa,wb,Option.some.inj loc⟩

theorem oldCo {i j : Node E} (q : co X i j) :
    ∃ u w, i = .keep u ∧ j = .keep w ∧ X.coherence u w := by
  cases i <;> cases j <;> first | exact False.elim q | exact ⟨_,_,rfl,rfl,q⟩

theorem causal (ok : Consistent P X) {i j : Node E} : order P i j → cause X i j := by
  cases i <;> cases j <;> simp [order,cause]
  exact ok.programOrderCausal

set_option maxHeartbeats 800000 in
theorem trans (ok : Consistent P X) {i j k : Node E} :
    cause X i j → cause X j k → cause X i k := by
  cases i <;> cases j <;> cases k <;> simp [cause]
  exact ok.causeTrans

theorem maximal (h : Inventory P X m) (x : Row v d n) (f : F) (b : E) :
    ¬ X.coherence (m.writer x (.output f)) b := by
  intro later
  obtain ⟨_,wr,same⟩ := h.ok.coherenceTyped later
  have loc := same.symm.trans (h.store x f)
  rcases h.cover x f b wr loc with eq|old
  · rw [eq] at later
    exact h.ok.coherenceIrrefl _ later
  · exact h.ok.coherenceIrrefl _ (h.ok.coherenceTrans later old)

theorem acyclic (h : Inventory P X m) {i j : Node E}
    (prior : (execution P X m).cause i j) :
    ¬ Communication (program P m) (execution P X m) j i := by
  intro comm
  cases comm with
  | readsFrom read =>
    cases i with
    | keep e =>
      exact h.ok.noCommunicationCycle (a := e) (b := X.readsFrom e) prior (.readsFrom read)
    | signal | wait | copy => exact False.elim prior
  | fromRead read q =>
    obtain ⟨u,w,eq,rfl,old⟩ := oldCo q
    cases j with
    | keep e =>
      change Node.keep (X.readsFrom e) = Node.keep u at eq
      cases Node.keep.inj eq
      exact h.ok.noCommunicationCycle (a := w) (b := e) prior (.fromRead read old)
    | signal | wait => contradiction
    | copy r k f =>
      obtain ⟨e,hit,rfl⟩ := (live P m r k f).mp read
      change Node.keep (m.write (.output r (e.row B d r) f) 0) = Node.keep u at eq
      cases Node.keep.inj eq
      exact maximal h ⟨r,e,hit⟩ f w old

set_option maxHeartbeats 1000000 in
theorem consistent (h : Inventory P X m) :
    Consistent (program P m) (execution P X m) where
  rfIsWrite := by
    intro i rd
    cases i with
    | keep e => exact h.ok.rfIsWrite (r := e) rd
    | signal => contradiction
    | wait => rfl
    | copy r k f =>
      obtain ⟨e,hit,rfl⟩ := (live P m r k f).mp rd
      exact h.write ⟨r,e,hit⟩ f
  rfSameAddress := by
    intro i rd
    cases i with
    | keep e => exact congrArg some (h.ok.rfSameAddress (r := e) rd)
    | signal => contradiction
    | wait => rfl
    | copy r k f =>
      obtain ⟨e,hit,rfl⟩ := (live P m r k f).mp rd
      exact congrArg some (h.store ⟨r,e,hit⟩ f)
  valueAgreement := by
    intro i rd
    cases i with
    | keep e => exact h.ok.valueAgreement (r := e) rd
    | signal => contradiction
    | wait | copy => rfl
  programOrderCausal := fun edge => causal h.ok edge
  directSyncCausal := by
    intro i rd rel acq scope
    cases i with
    | keep e => exact h.ok.directSyncCausal (r := e) rd rel acq scope
    | signal | copy => exact False.elim acq
    | wait => exact True.intro
  causeTrans := fun u w => trans h.ok u w
  causeIrrefl := by
    intro i bad
    cases i with
    | keep e => exact h.ok.causeIrrefl e bad
    | signal | wait | copy => exact False.elim bad
  coherenceTyped := by
    intro i j q
    obtain ⟨u,w,rfl,rfl,old⟩ := oldCo q
    have data := h.ok.coherenceTyped old
    exact ⟨data.1,data.2.1,congrArg some data.2.2⟩
  coherenceTrans := by
    intro i j k left right
    obtain ⟨u,w,rfl,rfl,uw⟩ := oldCo left
    obtain ⟨z,t,eq,rfl,zt⟩ := oldCo right
    cases Node.keep.inj eq
    exact h.ok.coherenceTrans uw zt
  coherenceIrrefl := by
    intro i bad
    obtain ⟨u,w,rfl,eq,old⟩ := oldCo bad
    cases Node.keep.inj eq
    exact h.ok.coherenceIrrefl _ old
  coherenceTotal := by
    intro i j wi wj loc ne
    rcases conflicts wi wj loc with ⟨rfl,rfl⟩|⟨u,w,rfl,rfl,wu,ww,eq⟩
    · exact (ne rfl).elim
    · exact h.ok.coherenceTotal wu ww eq (fun id => ne (congrArg Node.keep id))
  causalWritesCoherent := by
    intro i j wi wj loc edge
    rcases conflicts wi wj loc with ⟨rfl,rfl⟩|⟨u,w,rfl,rfl,wu,ww,eq⟩
    · exact False.elim edge
    · exact h.ok.causalWritesCoherent wu ww eq edge
  initializationCoherent := by
    intro i j wi wj loc init regular
    rcases conflicts wi wj loc with ⟨rfl,rfl⟩|⟨u,w,rfl,rfl,wu,ww,eq⟩
    · exact False.elim init
    · exact h.ok.initializationCoherent wu ww eq init regular
  noCommunicationCycle := fun prior => acyclic h prior

#assert_proof_axioms retains
#assert_proof_axioms live
#assert_proof_axioms occupied
#assert_proof_axioms writer
#assert_proof_axioms conflicts
#assert_proof_axioms oldCo
#assert_proof_axioms causal
#assert_proof_axioms trans
#assert_proof_axioms maximal
#assert_proof_axioms acyclic
#assert_proof_axioms consistent
#print axioms retains
#print axioms live
#print axioms occupied
#print axioms writer
#print axioms conflicts
#print axioms oldCo
#print axioms causal
#print axioms trans
#print axioms maximal
#print axioms acyclic
#print axioms consistent
end Q1.Progress.Output.DHost.Append
