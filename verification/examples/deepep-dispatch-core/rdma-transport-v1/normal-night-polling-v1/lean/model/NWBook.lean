import NWPoll

/-! Construct one infinite word graph. All finite cuts use the very same
read source, value, and restriction of its two binary relations. The
construction need not be a completed mixed data/control execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

def ordered (v : Pair.Trace B) (n : Nat) (a b : Node) :=
  Writes v n a ∧ key a = key b ∧
    ((Writes v n b ∧ clock a < clock b) ∨ (Reads v n b ∧ clock a ≤ clock (source v b)))

def serial (v : Pair.Trace B) (n : Nat) :=
  { Pulse.run v n with cause := ordered v n }

def book (v : Pair.Trace B) : Execution Node Nat where
  readsFrom := source v
  readValue := number v
  coherence a b := Written v a ∧ Written v b ∧ key a = key b ∧ clock a < clock b
  cause a b := Written v a ∧ key a = key b ∧
    ((Written v b ∧ clock a < clock b) ∨
      (Reads v (clock b) b ∧ clock a ≤ clock (source v b)))

theorem readAt : Reads v n r ↔ clock r ≤ n ∧ Reads v (clock r) r := by
  cases r with
  | put => simp [Reads]
  | get c w i =>
    simp only [Reads,clock]
    exact ⟨fun h => ⟨h.1,Nat.lt_succ_self _,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

private theorem seenWrite (e : Writes v n a) : live v n n a :=
  ⟨(writeAt.mp e).1,.inl e⟩

private theorem seenRead (e : Reads v n r) : live v n n r :=
  ⟨(readAt.mp e).1,.inr e⟩

theorem bookAt (v : Pair.Trace B) (n : Nat) : part v (book v) n = serial v n := by
  have co : (part v (book v) n).coherence = (serial v n).coherence := by
    funext x y
    apply propext
    constructor
    · rintro ⟨l,r,a,b,k,lt⟩
      exact ⟨writeAt.mpr ⟨l.1,a⟩,writeAt.mpr ⟨r.1,b⟩,k,lt⟩
    rintro ⟨a,b,k,lt⟩
    exact ⟨seenWrite a,seenWrite b,(writeAt.mp a).2,(writeAt.mp b).2,k,lt⟩
  have ca : (part v (book v) n).cause = (serial v n).cause := by
    funext x y
    apply propext
    constructor
    · rintro ⟨l,r,a,k,p⟩
      exact ⟨writeAt.mpr ⟨l.1,a⟩,k,p.imp
        (fun e => ⟨writeAt.mpr ⟨r.1,e.1⟩,e.2⟩) (fun e => ⟨readAt.mpr ⟨r.1,e.1⟩,e.2⟩)⟩
    rintro ⟨a,k,(⟨b,lt⟩|⟨b,le⟩)⟩
    · exact ⟨seenWrite a,seenWrite b,(writeAt.mp a).2,k,.inl ⟨(writeAt.mp b).2,lt⟩⟩
    exact ⟨seenWrite a,seenRead b,(writeAt.mp a).2,k,.inr ⟨(readAt.mp b).2,le⟩⟩
  change Execution.mk (source v) (number v)
    (part v (book v) n).coherence (part v (book v) n).cause =
      Execution.mk (source v) (number v) (serial v n).coherence (serial v n).cause
  rw [co,ca]

theorem serialValid (g : Backed v n) : Consistent (issuer v n) (serial v n) := by
  have p := Pulse.valid g
  refine ⟨p.rfIsWrite,p.rfSameAddress,p.valueAgreement,?_,?_,?_,?_,
    p.coherenceTyped,p.coherenceTrans,p.coherenceIrrefl,p.coherenceTotal,?_,
    p.initializationCoherent,?_⟩
  · rintro a b ⟨x,y,k,_,lt,_⟩
    exact ⟨x,k,.inl ⟨y,lt⟩⟩
  · intro r rd _ _ _
    have ask : Reads v n r := Pulse.rd.mp rd
    obtain ⟨w,k,_⟩ := Pulse.backed g ask
    exact ⟨w,k,.inr ⟨ask,Nat.le_refl _⟩⟩
  · rintro a b d ⟨x,k,step⟩ ⟨y,h,tail⟩
    have lt := (step.resolve_right (fun e => Pulse.disjoint y e.1)).2
    exact ⟨x,k.trans h,tail.imp (fun e => ⟨e.1,Nat.lt_trans lt e.2⟩)
      (fun e => ⟨e.1,Nat.le_trans (Nat.le_of_lt lt) e.2⟩)⟩
  · rintro a ⟨x,_,(e|e)⟩
    · exact Nat.lt_irrefl _ e.2
    exact Pulse.disjoint x e.1
  · intro a b _ wr _ edge
    have y : Writes v n b := Pulse.wr.mp wr
    exact ⟨edge.1,y,edge.2.1,(edge.2.2.resolve_right (fun e => Pulse.disjoint y e.1)).2⟩
  intro a b edge comm
  cases comm with
  | readsFrom rd => exact Pulse.disjoint edge.1 (Pulse.rd.mp rd)
  | fromRead rd co =>
    have y : Reads v n b := Pulse.rd.mp rd
    have le := (edge.2.2.resolve_left (fun e => Pulse.disjoint e.1 y)).2
    exact Nat.not_lt_of_ge le co.2.2.2

theorem bookStream (h : ∀ n, Backed v n) : Stream v (book v) := by
  refine ⟨fun n => ?_,fun _ _ _ _ _ => rfl⟩
  rw [bookAt]
  exact serialValid (h n)

theorem stream_iff (v : Pair.Trace B) : (∃ X, Stream v X) ↔ ∀ n, Backed v n :=
  ⟨fun ⟨_,s⟩ => s.history,fun h => ⟨_,bookStream h⟩⟩

theorem sourceService_iff (v : Pair.Trace B) :
    (∃ X, Stream v X ∧ Arrivals v X) ↔
      (∀ n, Backed v n) ∧ ∀ c, (v.channel c).Visible := by
  constructor
  · rintro ⟨X,s,service⟩
    exact ⟨s.history,visible s service⟩
  rintro ⟨g,fair⟩
  exact ⟨_,bookStream g,arrivalsOfVisible (bookStream g) fair⟩

#assert_proof_axioms readAt
#assert_proof_axioms bookAt
#assert_proof_axioms serialValid
#assert_proof_axioms bookStream
#assert_proof_axioms stream_iff
#assert_proof_axioms sourceService_iff
#print axioms sourceService_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
