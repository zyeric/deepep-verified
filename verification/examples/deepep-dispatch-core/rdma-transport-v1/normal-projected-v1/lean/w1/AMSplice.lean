import AMGreatest

/-! Compress a path at the endpoints of the inserted edges. Only
the inserted edges have mapped endpoints by construction. The interior
of any intervening field path may contain metadata-only inspections. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Event Posting)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 23500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {s : Source v n u} {p : Posting v}
    {R : Event p → Event p → Prop} {M : s.g.E → s.g.E → Prop}
    {i j l : Event p} {e f : s.g.E}

def Contains (p : Posting v) (s : Source v n u) (R : Event p → Event p → Prop)
    (M : s.g.E → s.g.E → Prop) :=
  ∀ i j e f, Image p s i e → Image p s j f → Chain R i j → M e f

def Composes (s : Source v n u) (M : s.g.E → s.g.E → Prop) :=
  ∀ e f g, Marked s e → Marked s f → Marked s g → M e f → M f g → M e g

def splice (p : Posting v) (s : Source v n u) (R : Event p → Event p → Prop)
    (M : s.g.E → s.g.E → Prop) (i j : Event p) :=
  R i j ∨ ∃ e f, Image p s i e ∧ Image p s j f ∧ M e f

def segment (R : Event p → Event p → Prop) (i j : Event p) := i = j ∨ Chain R i j

theorem prepend (a : Chain R i j) (b : segment R j l) : segment R i l := by
  rcases b with rfl|b
  · exact .inr a
  exact .inr (a.join b)

theorem spliced (fx : Fixed p s cold) (paths : Contains p s R M) (joins : Composes s M)
    (go : Chain (splice p s R M) i j) :
    Chain R i j ∨ ∃ a x, Image p s a x ∧ segment R i a ∧
      ∀ b y, Image p s b y → segment R j b → M x y := by
  have mark {a x} (hit : Image p s a x) := (fx.range x).mp ⟨a,hit⟩
  induction go with
  | @edge a b step =>
    rcases step with direct|⟨x,y,l,r,xy⟩
    · exact .inl (.edge direct)
    refine .inr ⟨a,x,l,.inl rfl,?_⟩
    intro c z hit into
    rcases into with rfl|path
    · have eq := (fx.exactPair _ _ _ _ r hit).mp rfl
      exact eq ▸ xy
    exact joins _ _ _ (mark l) (mark r) (mark hit) xy (paths _ _ _ _ r hit path)
  | join _ _ first last =>
    rcases first with left|⟨a,x,l,head,mid⟩
    · rcases last with right|⟨b,y,r,after,tail⟩
      · exact .inl (left.join right)
      exact .inr ⟨b,y,r,prepend left after,tail⟩
    refine .inr ⟨a,x,l,head,?_⟩
    intro c z hit into
    rcases last with right|⟨b,y,r,after,tail⟩
    · exact mid _ _ hit (prepend right into)
    exact joins _ _ _ (mark l) (mark r) (mark hit) (mid b y r after) (tail c z hit into)

theorem spliced_iff (fx : Fixed p s cold) (paths : Contains p s R M) (joins : Composes s M)
    (a : Image p s i e) (b : Image p s j f) :
    Chain (splice p s R M) i j ↔ M e f := by
  refine ⟨?_,fun edge => .edge (.inr ⟨e,f,a,b,edge⟩)⟩
  intro go
  rcases spliced fx paths joins go with straight|⟨k,x,l,head,tail⟩
  · exact paths i j e f a b straight
  have to := tail j f b (.inl rfl)
  rcases head with rfl|path
  · have eq := (fx.exactPair _ _ _ _ l a).mp rfl
    exact eq ▸ to
  exact joins _ _ _ ((fx.range _).mp ⟨_,a⟩) ((fx.range _).mp ⟨_,l⟩)
    ((fx.range _).mp ⟨_,b⟩) (paths _ _ _ _ a l path) to

#assert_proof_axioms spliced
#assert_proof_axioms spliced_iff
#print axioms spliced_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
