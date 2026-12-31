import AMTransmit

/-! Contract the sole incoming local basis edge of an inspection only
inside the path argument. No event identity is claimed for that read.
Every chain of the weaker field program between *marked* events is
realized as strict cause in the device graph, including paths through
metadata-only readers and transitive paths across rows. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event active)
open EveningC.SerialCut (program)
open Entrance
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {cold : v.state 0 = Pair.initial B} {p : Posting v}
    {s : Source v n u} {i j : Event p} {e f : s.g.E}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

noncomputable def rootOf (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    {p : Posting v} (i : Event p) : Event p :=
  if Inspects i then (_root_.W2.Stream.trace u.bytes cold p).fromWrite i else i

theorem untouched (fx : Fixed p s cold) (a : Image p s i e) : rootOf u cold i = i := by
  exact ite_eq_right (((fx.domain i).mp ⟨e,a⟩).2)

def SendsWeak (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (s : Source v n u) {p : Posting v} (i j : Event p) :=
  ∃ e f, Image p s (rootOf u cold i) e ∧ Image p s (rootOf u cold j) f ∧
    (e = f ∨ s.g.x.cause e f)

theorem stepWeak (done : v.Finished n) (fx : Fixed p s cold) (sep : Separates s)
    (edge : FieldOrder.steps u cold p i j) : SendsWeak u cold s i j := by
  rcases edge with adj|dep
  · have mk {w} (wr : (sch).access w = .write) : ∃ e, Image p s w e := by
      obtain ⟨a,rfl⟩ := (stores cold done p u w).mp wr
      exact ⟨_,.wr a⟩
    have carry {a b} {x y : s.g.E} (l : Image p s a x) (r : Image p s b y)
        (d : localOrder (program sch) a b) : s.g.x.cause x y :=
      transferLocal (FieldOrder.self u cold p) (FieldOrder.canonical u cold p).1.valid sep l r d
    by_cases second : Inspects j
    · have rd := (inspections (n := n) cold p u j second).1
      have eq := (basis_source (_root_.W2.Stream.spans u.bytes cold p) rd).mp adj
      obtain ⟨x,hit⟩ := mk (read_right rd adj.1)
      have to : rootOf u cold j = i := (ite_eq_left second).trans eq.symm
      unfold SendsWeak
      rw [untouched fx hit,to]
      exact ⟨x,x,hit,hit,.inl rfl⟩
    obtain ⟨y,r⟩ := (fx.domain j).mpr ⟨Deps.flowLive u cold p (.inl adj.1),second⟩
    unfold SendsWeak
    rw [untouched fx r]
    by_cases first : Inspects i
    · have rd := (inspections (n := n) cold p u i first).1
      have spans := (_root_.W2.Stream.spans u.bytes cold p).spans i rd
      obtain ⟨x,sent⟩ := mk spans.writer
      have pair : localOrder (program sch) ((sch).fromWrite i) j :=
        ⟨EveningC.SerialCut.trans spans.supply adj.1.1,spans.alias.trans adj.1.2.1,
          .inl ⟨spans.writer,.inr (read_left rd adj.1)⟩⟩
      rw [show rootOf u cold i = (sch).fromWrite i from ite_eq_left first]
      exact ⟨x,y,sent,r,.inr (carry sent r pair)⟩
    obtain ⟨x,l⟩ := (fx.domain i).mpr ⟨left_active adj.1,first⟩
    rw [untouched fx l]
    exact ⟨x,y,l,r,.inr (carry l r adj.1)⟩
  obtain ⟨x,y,l,r,lt⟩ := selected s cold done dep
  unfold SendsWeak
  rw [untouched fx l,untouched fx r]
  exact ⟨x,y,l,r,.inr lt⟩

theorem chainWeak (done : v.Finished n) (fx : Fixed p s cold) (sep : Separates s)
    (path : Chain (FieldOrder.steps u cold p) i j) : SendsWeak u cold s i j := by
  induction path with
  | edge edge => exact stepWeak done fx sep edge
  | join _ _ a b =>
    obtain ⟨x,y,l,m,xy⟩ := a
    obtain ⟨y',z,m',r,yz⟩ := b
    have eq := (fx.exactPair _ _ _ _ m m').mp rfl
    subst y'
    refine ⟨x,z,l,r,?_⟩
    rcases xy with rfl|xy
    · exact yz
    rcases yz with rfl|yz
    · exact .inr xy
    exact .inr (s.g.ok.causeTrans xy yz)

theorem chainDevice (done : v.Finished n) (fx : Fixed p s cold) (sep : Separates s)
    (a : Image p s i e) (b : Image p s j f)
    (path : Chain (FieldOrder.steps u cold p) i j) : s.g.x.cause e f := by
  have hit := chainWeak done fx sep path
  unfold SendsWeak at hit
  rw [untouched fx a,untouched fx b] at hit
  obtain ⟨x,y,l,r,xy⟩ := hit
  have xe := (fx.exactPair _ _ _ _ l a).mp rfl
  have yf := (fx.exactPair _ _ _ _ r b).mp rfl
  subst x y
  rcases xy with eq|yes
  · have ij := (fx.exactPair _ _ _ _ a b).mpr eq
    subst j
    exact (EveningC.SerialCut.irrefl _ (path.clock (FieldOrder.chronological u cold p))).elim
  exact yes

#assert_proof_axioms untouched
#assert_proof_axioms stepWeak
#assert_proof_axioms chainWeak
#assert_proof_axioms chainDevice
#print axioms chainDevice
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
