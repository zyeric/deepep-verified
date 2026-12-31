import EVSourceSemantics

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceNative
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

/-- A comparison relation which already includes direct constraints. -/
structure ClosedOver (s : Graph) (R : s.E → s.E → Prop) : Prop where
  po : ∀ i j, s.p.programOrder i j → R i j
  sync : ∀ i j, Prune.Sync s.p s.x.readsFrom i j → R i j
  trans : ∀ i j k, R i j → R j k → R i k

def Explains (s : Graph) (R : s.E → s.E → Prop) : Prop :=
  ∀ i j, s.x.cause i j → R i j

open DHost.Append (Node)
variable {d : D} {s : Graph} {m : Direct.Map v d n s.E s.A}
    (inv : DHost.Inventory s.p s.x m)
local notation "ext0" => DHost.Append.graph s inv

theorem dropHost {R : (ext0).E → (ext0).E → Prop} (closed0 : ClosedOver ext0 R) :
    ClosedOver s (fun i j => R (.keep i) (.keep j)) := by
  refine ⟨fun i j edge => closed0.po _ _ edge,?_,fun _ _ _ => closed0.trans _ _ _⟩
  exact fun i j edge => closed0.sync _ _ ⟨congrArg Node.keep edge.1,edge.2⟩

theorem hostIff {R : (ext0).E → (ext0).E → Prop} (closed0 : ClosedOver ext0 R) :
    Explains ext0 R ↔ Explains s (fun i j => R (.keep i) (.keep j)) := by
  refine ⟨fun all i j c => all _ _ c,?_⟩
  intro old
  have signal : R .signal .wait :=
    closed0.sync .signal .wait ⟨rfl,rfl,True.intro,True.intro,True.intro⟩
  have ends (a : s.E) : R (.keep a) .signal := closed0.po _ _ True.intro
  have starts (r k f) : R .wait (.copy r k f) := closed0.po _ _ True.intro
  intro a b h0
  cases a <;> cases b
  · exact old _ _ h0
  · exact ends _
  · exact closed0.trans _ _ _ (ends _) signal
  · exact closed0.trans _ _ _ (closed0.trans _ _ _ (ends _) signal) (starts _ _ _)
  · exact False.elim h0
  · exact False.elim h0
  · exact signal
  · exact closed0.trans _ _ _ signal (starts _ _ _)
  · exact False.elim h0
  · exact False.elim h0
  · exact False.elim h0
  · exact starts _ _ _
  all_goals exact False.elim h0

#assert_proof_axioms dropHost
#assert_proof_axioms hostIff
#print axioms hostIff
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
