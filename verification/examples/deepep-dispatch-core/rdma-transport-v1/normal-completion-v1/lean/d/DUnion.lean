import DRestrict

/-! A reference construction, with explicit separation of physical
cells between components. An optional rank orders entire components.
No order between distinct components of equal rank is inferred. -/
namespace Q1.Progress.Output.Dispatch.Union
open CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
variable {I : Type} (F : I → Graph) (rank : I → Nat)
abbrev E := (i : I) × (F i).E
abbrev A := (i : I) × (F i).A

inductive Same (r : ∀ i, (F i).E → (F i).E → Prop) : E F → E F → Prop
  | both {i x y} : r i x y → Same r ⟨i,x⟩ ⟨i,y⟩

theorem same {rel : ∀ i, (F i).E → (F i).E → Prop} {i : I} {x y : (F i).E} :
    Same F rel ⟨i,x⟩ ⟨i,y⟩ ↔ rel i x y := by
  constructor
  · intro h; cases h; assumption
  · exact Same.both

def p : Program (E F) (A F) Nat where
  access u := (F u.1).p.access u.2
  address u := ⟨u.1,(F u.1).p.address u.2⟩
  writeValue u := (F u.1).p.writeValue u.2
  programOrder := Same F (fun i => (F i).p.programOrder)
  release u := (F u.1).p.release u.2
  acquire u := (F u.1).p.acquire u.2
  scopeCompatible := Same F (fun i => (F i).p.scopeCompatible)
  initializes u := (F u.1).p.initializes u.2

def x : Execution (E F) Nat where
  readsFrom u := ⟨u.1,(F u.1).x.readsFrom u.2⟩
  readValue u := (F u.1).x.readValue u.2
  coherence := Same F (fun i => (F i).x.coherence)
  cause u v := rank u.1 < rank v.1 ∨ Same F (fun i => (F i).x.cause) u v

theorem cause {i} {a b : (F i).E} :
    (x F rank).cause ⟨i,a⟩ ⟨i,b⟩ ↔ (F i).x.cause a b :=
  ⟨fun e => (same F).mp (e.resolve_left (Nat.lt_irrefl _)),fun h => .inr (.both h)⟩

theorem communication {a b : E F} (edge : Communication (p F) (x F rank) a b) :
    Same F (fun i => Communication (F i).p (F i).x) a b := by
  cases edge with
  | readsFrom hr =>
    obtain ⟨i,r⟩ := b
    exact .both (.readsFrom hr)
  | fromRead hr co =>
    obtain ⟨i,r⟩ := a
    change Same F _ ⟨i,(F i).x.readsFrom r⟩ b at co
    cases co with
    | both h => exact .both (.fromRead hr h)

theorem consistent : Consistent (p F) (x F rank) := by
  constructor
  · rintro ⟨i,r⟩ hr
    exact (F i).ok.rfIsWrite hr
  · rintro ⟨i,r⟩ hr
    exact congrArg (Sigma.mk i) ((F i).ok.rfSameAddress hr)
  · rintro ⟨i,r⟩ hr
    exact (F i).ok.valueAgreement hr
  · intro a b po
    cases po with
    | @both i a b h => exact .inr (.both ((F i).ok.programOrderCausal h))
  · rintro ⟨i,r⟩ rd rel acq scope
    exact .inr (.both ((F i).ok.directSyncCausal rd rel acq ((same F).mp scope)))
  · rintro a b c (ab|ab) (bc|bc)
    · exact .inl (Nat.lt_trans ab bc)
    · cases bc; exact .inl ab
    · cases ab; exact .inl bc
    · cases ab with
      | @both i _ _ left =>
        cases bc with
        | both right => exact .inr (.both ((F i).ok.causeTrans left right))
  · rintro ⟨i,a⟩ loop
    exact (F i).ok.causeIrrefl _ ((cause F rank).mp loop)
  · intro a b co
    cases co with
    | @both i a b h =>
      obtain ⟨wa,wb,loc⟩ := (F i).ok.coherenceTyped h
      exact ⟨wa,wb,congrArg (Sigma.mk i) loc⟩
  · intro a b c ab bc
    cases ab with
    | @both i _ _ left =>
      cases bc with
      | both right => exact .both ((F i).ok.coherenceTrans left right)
  · rintro ⟨i,a⟩ loop
    exact (F i).ok.coherenceIrrefl _ ((same F).mp loop)
  · rintro ⟨i,a⟩ ⟨j,b⟩ wa wb loc ne
    have ij : i = j := congrArg Sigma.fst loc
    subst j
    have eq : (F i).p.address a = (F i).p.address b := eq_of_heq (Sigma.mk.inj loc).2
    exact ((F i).ok.coherenceTotal wa wb eq (fun e => ne (congrArg (Sigma.mk i) e))).imp
      Same.both Same.both
  · rintro ⟨i,a⟩ ⟨j,b⟩ wa wb loc edge
    have ij : i = j := congrArg Sigma.fst loc
    subst j
    exact .both ((F i).ok.causalWritesCoherent wa wb (eq_of_heq (Sigma.mk.inj loc).2)
      ((cause F rank).mp edge))
  · rintro ⟨i,a⟩ ⟨j,b⟩ wa wb loc ia ib
    have ij : i = j := congrArg Sigma.fst loc
    subst j
    exact .both ((F i).ok.initializationCoherent wa wb (eq_of_heq (Sigma.mk.inj loc).2) ia ib)
  · intro a b ab ba
    cases communication F rank ba with
    | @both i b a h => exact (F i).ok.noCommunicationCycle ((cause F rank).mp ab) h

def graph : Graph := ⟨E F,A F,p F,x F rank,consistent F rank⟩

def incl (i : I) : Image (graph F rank) (F i).p where
  event e := ⟨i,e⟩
  addr a := ⟨i,a⟩
  inj e := eq_of_heq (Sigma.mk.inj e).2
  separate e := eq_of_heq (Sigma.mk.inj e).2
  typed _ := rfl
  located _ := rfl
  stores _ _ := rfl
  init _ := Iff.rfl
  ordered h := .inr (.both ((F i).ok.programOrderCausal h))
  release h := h
  acquire h := h
  scope h := .both h
  cover := by
    rintro a ⟨j,w⟩ _ loc
    have ji : j = i := congrArg Sigma.fst loc
    subst j
    exact ⟨w,rfl⟩

theorem exactRun (i : I) (other : ∀ e, (F i).p.access e ≠ .read →
    (F i).x.readsFrom e = e) : (incl F rank i).localRun = (F i).x := by
  let m := incl F rank i
  have rf : m.localRun.readsFrom = (F i).x.readsFrom := by
    funext e
    by_cases read : (F i).p.access e = .read
    · exact m.inj (m.actual read)
    · simp only [Image.localRun,dite_eq_right read,other e read]
  have co : m.localRun.coherence = (F i).x.coherence :=
    funext fun _ => funext fun _ => propext (same F)
  have edge : m.localRun.cause = (F i).x.cause :=
    funext fun _ => funext fun _ => propext (cause F rank)
  change Execution.mk m.localRun.readsFrom (F i).x.readValue m.localRun.coherence
    m.localRun.cause = (F i).x
  rw [rf,co,edge]

#assert_proof_axioms consistent
#assert_proof_axioms incl
#assert_proof_axioms exactRun
#print axioms consistent
#print axioms exactRun
end Q1.Progress.Output.Dispatch.Union
