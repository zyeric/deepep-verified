import CacheBridge

/-! For any checked timing certificate, there is a serial byte view that
realizes it. This is a consistency witness only. It assigns no hardware clock. -/
namespace N9.Handoff.Cache.Witness
open CommVerify.EventGraph CommVerify.ProxySnapshot

abbrev Event (ts : List Ticket) (k : Nat) := Fin ts.length × Fin k × Bool
variable {ts : List Ticket} {k : Nat}
def loc (a : Event ts k) := (a.1.val % 4, a.2.1)
def time (a : Event ts k) := if a.2.2 then ts[a.1].acquire else ts[a.1].post

def program (ts : List Ticket) (k : Nat) (input : Nat → Packet) :
    Program (Event ts k) (Nat × Fin k) Nat where
  access a := if a.2.2 then .read else .write
  address := loc
  writeValue a := input a.1.val a.2.1.val
  programOrder := fun a b => time a < time b
  release := fun _ => False
  acquire := fun _ => False
  scopeCompatible := fun _ _ => False
  initializes := fun _ => False

def execution (ts : List Ticket) (k : Nat) (input : Nat → Packet) : Execution (Event ts k) Nat where
  readsFrom a := (a.1,a.2.1,false)
  readValue a := input a.1.val a.2.1.val
  coherence a b := a.2.2 = false ∧ b.2.2 = false ∧ loc a = loc b ∧ a.1.val < b.1.val
  cause a b := time a < time b

theorem access (k : Nat) (input : Nat → Packet) (w : Event ts k) :
    (program ts k input).access w = .write ↔ w.2.2 = false := by
  cases e : w.2.2 <;> simp [program,e]

theorem valid (h : Check ts) (k : Nat) (input : Nat → Packet) :
    Consistent (program ts k input) (execution ts k input) where
  rfIsWrite := fun _ => rfl
  rfSameAddress := fun _ => rfl
  valueAgreement := fun _ => rfl
  programOrderCausal := fun t => t
  directSyncCausal := fun _ empty => False.elim empty
  causeTrans := fun x y => Nat.lt_trans x y
  causeIrrefl := fun _ => Nat.lt_irrefl _
  coherenceTyped := fun t => ⟨(access k input _).mpr t.1,(access k input _).mpr t.2.1,t.2.2.1⟩
  coherenceTrans := fun x y => ⟨x.1,y.2.1,x.2.2.1.trans y.2.2.1,Nat.lt_trans x.2.2.2 y.2.2.2⟩
  coherenceIrrefl := fun _ t => Nat.lt_irrefl _ t.2.2.2
  coherenceTotal := by
    intro a b x y locs diff
    have u := (access _ _ _).mp x
    have v := (access _ _ _).mp y
    rcases Nat.lt_trichotomy a.1.val b.1.val with lt | eq | gt
    · exact .inl ⟨u,v,locs,lt⟩
    · exact (diff (Prod.ext (Fin.ext eq) (Prod.ext (congrArg Prod.snd locs) (u.trans v.symm)))).elim
    · exact .inr ⟨v,u,locs.symm,gt⟩
  causalWritesCoherent := by
    intro a b x y locs t
    have u := (access _ _ _).mp x
    have v := (access _ _ _).mp y
    refine ⟨u,v,locs,?_⟩
    change time a < time b at t
    simp only [time,u,v,Bool.false_eq_true,↓reduceIte] at t
    rcases Nat.lt_trichotomy a.1.val b.1.val with lt | eq | gt
    · exact lt
    · exact (Nat.ne_of_lt t (congrArg (fun i : Fin ts.length => ts[i].post) (Fin.ext eq))).elim
    · have old := prior h b.1 a.1 gt (congrArg Prod.fst locs.symm)
      have early := (h.1 a.1).2.1
      have after := Nat.lt_trans (h.1 b.1).2.2.1 (h.1 b.1).2.2.2.1
      exact (Nat.lt_asymm t (Nat.lt_trans after (Nat.lt_trans old early))).elim
  initializationCoherent := fun _ _ _ bad => False.elim bad
  noCommunicationCycle := by
    intro a b t com
    change time a < time b at t
    cases com with
    | readsFrom rd =>
      have reader : a.2.2 = true := by cases e : a.2.2 <;> simp_all [program]
      simp only [time,execution,reader,↓reduceIte,Bool.false_eq_true] at t
      exact Nat.lt_asymm (h.1 a.1).2.2.1 t
    | fromRead rd co =>
      have reader : b.2.2 = true := by cases e : b.2.2 <;> simp_all [program]
      have before := prior h b.1 a.1 co.2.2.2 (congrArg Prod.fst co.2.2.1)
      simp only [time,reader,co.2.1,Bool.false_eq_true,↓reduceIte] at t
      exact Nat.lt_asymm t (Nat.lt_trans (h.1 b.1).2.2.2.1 (Nat.lt_trans before (h.1 a.1).2.1))

def serial (h : Check ts) (k : Nat) (input : Nat → Packet) (need : Nat → Nat → Prop) :
    Hop ts.length k input input need where
  ticks := ts
  count := rfl
  control := h
  E := Event ts k
  A := Nat × Fin k
  memory := {
    p := program ts k input
    x := execution ts k input
    ok := valid h k input
    write := fun q b => (q,b,false)
    read := fun q b => (q,b,true)
    arrival := time
    view := fun q _ => ⟨ts[q].acquire,ts[q].acquire,ts[q].finish,ts[q].acquire,false⟩
    writer := fun _ _ => ⟨rfl,fun no => no⟩
    reader := fun _ _ _ => ⟨rfl,rfl⟩
    cells := by
      intro q b z wr addr
      exact .inr ⟨z.1,Prod.ext rfl (Prod.ext (congrArg Prod.snd addr)
        ((access _ _ _).mp wr)),congrArg Prod.fst addr⟩
    order := by
      intro q j b early slot
      refine ⟨rfl,rfl,Prod.ext slot rfl,?_⟩
      rcases Nat.lt_trichotomy q.val j.val with lt | eq | gt
      · exact lt
      · rw [Fin.ext eq] at early
        obtain ⟨_,_,_,_,_⟩ := h.1 j; omega
      · have := prior h j q gt slot.symm
        obtain ⟨_,_,_,_,_⟩ := h.1 j
        obtain ⟨_,_,_,_,_⟩ := h.1 q
        omega
    serial := by
      intro q b _ z co
      have before := prior h q z.1 co.2.2.2 (congrArg Prod.fst co.2.2.1)
      change ts[q].acquire < time z
      simp [time,co.2.1]
      exact Nat.lt_trans (h.1 q).2.2.2.1 (Nat.lt_trans before (h.1 z.1).2.1)
    arrived := fun q _ _ => Nat.le_of_lt (Nat.lt_trans (h.1 q).2.2.1 (h.1 q).2.2.2.1)
    beforePost := fun q _ => ⟨Nat.le_of_lt (h.1 q).2.1,Nat.le_refl _⟩
    accessWindow := fun q _ _ => by
      have le := Nat.le_of_lt (h.1 q).2.2.2.1
      exact ⟨rfl,⟨Nat.le_refl _,le,le,fun _ => Nat.le_refl _⟩,Nat.le_refl _⟩
    importView := fun _ _ _ => .inl rfl }
  emitted := fun _ _ => rfl
  seen := fun _ _ _ => rfl

#assert_proof_axioms serial
end N9.Handoff.Cache.Witness
