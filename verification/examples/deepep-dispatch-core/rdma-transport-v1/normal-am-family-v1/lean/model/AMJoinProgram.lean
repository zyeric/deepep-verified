import AMJoinOrder

/-! Add read-only inspections to a complete graph. Their sources
are supplied writes. Release, acquire, scope and initialization on
the original graph are unchanged. The extra program order consists
of the original logical program edges between retained events. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent Program Communication)
set_option maxRecDepth 32768
set_option maxHeartbeats 13000000

variable {L D A B : Type} {P : Program L A Nat} {Q : Program D B Nat}
    {X : Execution L Nat} {Y : Execution D Nat} {R : L → D → Prop} {N : L → Prop}
    {F : Subtype N → D}

def native (Q : Program D B Nat) (N : L → Prop) : Side D N → Side D N → Prop
  | .inl a, .inl b => Q.programOrder a b
  | _, _ => False

def inserted (P : Program L A Nat) (R : L → D → Prop) (N : L → Prop)
    (a b : Side D N) := ∃ i j, maps R N i a ∧ maps R N j b ∧ P.programOrder i j

def program (P : Program L A Nat) (Q : Program D B Nat) (R : L → D → Prop)
    (N : L → Prop) (F : Subtype N → D) : Program (Side D N) B Nat where
  access := Sum.elim Q.access (fun _ => .read)
  address := Sum.elim Q.address (fun i => Q.address (F i))
  writeValue := Sum.elim Q.writeValue (fun i => P.writeValue i.val)
  programOrder a b := native Q N a b ∨ inserted P R N a b
  release := Sum.elim Q.release (fun _ => False)
  acquire := Sum.elim Q.acquire (fun _ => False)
  scopeCompatible a b := match a,b with
    | .inl x,.inl y => Q.scopeCompatible x y
    | _,_ => False
  initializes := Sum.elim Q.initializes (fun _ => False)

def coherence (Y : Execution D Nat) (N : L → Prop) : Side D N → Side D N → Prop
  | .inl a, .inl b => Y.coherence a b
  | _, _ => False

def execution (X : Execution L Nat) (Y : Execution D Nat) (R : L → D → Prop)
    (N : L → Prop) (F : Subtype N → D) : Execution (Side D N) Nat where
  readsFrom := Sum.elim (fun d => .inl (Y.readsFrom d)) (fun i => .inl (F i))
  readValue := Sum.elim Y.readValue (fun i => X.readValue i.val)
  coherence := coherence Y N
  cause := mixed X Y R N

structure ReadJoin (P : Program L A Nat) (Q : Program D B Nat)
    (X : Execution L Nat) (Y : Execution D Nat) (R : L → D → Prop)
    (N : L → Prop) (F : Subtype N → D) : Prop extends Order X Y R where
  read : ∀ i : Subtype N, P.access i.val = .read
  source : ∀ i, R (X.readsFrom i.val) (F i)
  writer : ∀ i, Q.access (F i) = .write
  value : ∀ i, X.readValue i.val = Q.writeValue (F i)
  later : ∀ i w, Y.coherence (F i) w →
    ∃ j, R j w ∧ X.coherence (X.readsFrom i.val) j

variable (l : Consistent P X) (r : Consistent Q Y) (good : ReadJoin P Q X Y R N F)
local notation "G" => program P Q R N F
local notation "Z" => execution X Y R N F

include l r good in
theorem noCycle {a b : Side D N} (edge : (Z).cause a b) : ¬ Communication G Z b a := by
  intro comm
  cases comm with
  | readsFrom rd =>
    cases a with
    | inl u => exact r.noCommunicationCycle edge (.readsFrom rd)
    | inr i =>
      have rev := (logical (N := N) l good.toOrder (a := .inr i)
        (b := .inl (F i)) (i := i.val) rfl (good.source i)).mp edge
      exact l.noCommunicationCycle rev (.readsFrom (good.read i))
  | fromRead rd co =>
    cases a with
    | inr w => cases b <;> cases co
    | inl w =>
      cases b with
      | inl u => exact r.noCommunicationCycle edge (.fromRead rd co)
      | inr i =>
        obtain ⟨j,hit,rank⟩ := good.later i w co
        have rev := (logical (N := N) l good.toOrder (a := .inl w) (b := .inr i)
          (j := i.val) hit rfl).mp edge
        exact l.noCommunicationCycle rev (.fromRead (good.read i) rank)

#assert_proof_axioms noCycle
#print axioms noCycle
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
