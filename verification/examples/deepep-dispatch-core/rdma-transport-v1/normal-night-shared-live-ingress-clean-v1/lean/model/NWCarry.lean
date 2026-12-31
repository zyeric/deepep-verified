import NWIssue
import EVWireCanon

/-! Each later release on the same word inherits all earlier sends.
For the witness this absorbs incoming paths to a writer before adding
the writer order itself. Publication is unchanged on other addresses. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open EveningC (Read)
open Pulse (Node Writes Reads clock key source)
open CommVerify.EventGraph (Program)
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b r : Node}


def carry (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (a : Carrier z p) (w : Node) :=
  Writes v n w ∧ ∃ q, publish z p H a q ∧ key q = key w ∧ clock q ≤ clock w

def versions {A : Type} (v : Pair.Trace B) (n : Nat) :
    A ⊕ Node → A ⊕ Node → Prop
  | .inr x, .inr y => (Pulse.run v n).coherence x y ∧ 0 < clock x
  | _, _ => False

local notation "pub0" => carry z p H
local notation "obs0" => observe z p H
local notation "view0" => slice z p
local notation "carried" => Fuse.execution Y (Pulse.run v n) pub0 obs0
local notation "program0" => Fuse.program (base z p H) (Pulse.code v n) pub0 obs0

theorem carries {j : Carrier z p} (pub : publish z p H j a) : pub0 j a :=
  ⟨pub.1,a,pub,rfl,Nat.le_refl _⟩

theorem carryForward {j : Carrier z p} (pub : pub0 j a)
    (later : (Pulse.run v n).coherence a b) : pub0 j b := by
  obtain ⟨_,q,start,loc,t⟩ := pub
  obtain ⟨_,wb,same,lt⟩ := later
  exact ⟨wb,q,start,loc.trans same,Nat.le_trans t (Nat.le_of_lt lt)⟩

theorem carryPath {e : Carrier z p ⊕ Node}
    (path : (carried).cause e (.inr a)) (later : (Pulse.run v n).coherence a b) :
    (carried).cause e (.inr b) := by
  cases path with
  | one edge =>
    cases e with
    | inl j => exact .one (carryForward edge later)
    | inr w =>
      have end0 : (Pulse.run v n).cause w a := edge
      exact False.elim (Pulse.disjoint later.1 end0.1)
  | @next x _ prior edge =>
    cases x with
    | inl j => exact .next prior (carryForward edge later)
    | inr w =>
      have end0 : (Pulse.run v n).cause w a := edge
      exact False.elim (Pulse.disjoint later.1 end0.1)

theorem inherits (h0 : Q1.Progress.Evening.Backed v n) :
    IssueOrder.Inherits carried (versions v n) := by
  constructor
  · rintro (i|x) (j|y) e <;> try contradiction
    exact e.1
  · rintro (i|x) (j|y) (l|w) e f <;> try contradiction
    exact ⟨(Pulse.valid h0).coherenceTrans e.1 f.1,e.2⟩
  rintro i (j|x) (l|y) path e <;> try contradiction
  exact carryPath path e.1

theorem earlyVersions (z : Supplied u fit h done) (p : Posting v) :
    ∀ k a b, versions v n a b → slice z p k b → slice z p k a := by
  rintro k (i|x) (j|y) e seen <;> try contradiction
  exact ⟨Nat.le_trans (Nat.le_of_lt e.1.2.2.2) seen.1,.inl e.1.1⟩

theorem carryCovers {i j : Carrier z p ⊕ Node}
    (e : (run z p H Y).cause i j) : (carried).cause i j := by
  apply Fuse.Path.least e
  · rintro (a|x) (b|y) edge
    · exact .one edge
    · exact .one (carries edge)
    · exact .one edge
    exact .one edge
  exact fun _ _ _ => Fuse.Path.chain

#assert_proof_axioms carries
#assert_proof_axioms carryForward
#assert_proof_axioms carryPath
#assert_proof_axioms inherits
#assert_proof_axioms earlyVersions
#assert_proof_axioms carryCovers
#print axioms inherits
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
