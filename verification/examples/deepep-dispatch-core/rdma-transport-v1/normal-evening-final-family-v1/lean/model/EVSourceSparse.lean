import EVSourceAppend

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

open Reference (Parts Component)
open W2PO W2PO.Sparse

variable {plan : D → CommVerify.DeepEP.Normal.Safe.Plan} {t : Parts plan} (norm : Parts.Normalized t)
local notation "sparse0" => sparse norm

/-- Exactly the old single-component flows and each explicit ingress
    byte to its own put. There is no full between-component order. -/
def Producers (R : (sparse0).graph.E → (sparse0).graph.E → Prop) :=
  (∀ k : Component, Explains (Parts.family t k) (fun a b => R ⟨k,a⟩ ⟨k,b⟩)) ∧
  ∀ d r, ∀ j : (plan d).Event r, ∀ byte f,
    R ((Parts.capture norm d).ingress j byte)
      ((Parts.capture norm d).ev j.1 r (.put j.2 f))

theorem sparseIff {R : (sparse0).graph.E → (sparse0).graph.E → Prop}
    (closed0 : ClosedOver (sparse0).graph R) :
    Explains (sparse0).graph R ↔ Producers norm R := by
  constructor
  · intro all
    exact ⟨fun _ _ _ h => all _ _ (.keep (.inr (.both h))),
      fun d r j byte f => all _ _ (.add ⟨d,r,j,byte,f,rfl,rfl⟩)⟩
  rintro ⟨local0,cross⟩
  have point : ∀ i j, (W2PO.Sparse.raw t).x.cause i j → R i j := by
    rintro _ _ (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both k a b edge => exact local0 k a b edge
  have send0 : ∀ i j, (sparse0).edge i j → R i j := by
    rintro _ _ ⟨d,r,j,byte,f,rfl,rfl⟩
    exact cross d r j byte f
  exact fun _ _ => Hull.least R point send0 closed0.trans

theorem bothHosts {d d' : D} {m : Direct.Map v d n (sparse0).graph.E (sparse0).graph.A}
    (first : DHost.Inventory (sparse0).graph.p (sparse0).graph.x m)
    {next : Direct.Map v d' n (DHost.Append.graph (sparse0).graph first).E
      (DHost.Append.graph (sparse0).graph first).A}
    (second : DHost.Inventory (DHost.Append.graph (sparse0).graph first).p
      (DHost.Append.graph (sparse0).graph first).x next)
    {R : (DHost.Append.graph (DHost.Append.graph (sparse0).graph first) second).E →
      (DHost.Append.graph (DHost.Append.graph (sparse0).graph first) second).E → Prop}
    (closed0 : ClosedOver (DHost.Append.graph (DHost.Append.graph (sparse0).graph first) second) R) :
    Explains (DHost.Append.graph (DHost.Append.graph (sparse0).graph first) second) R ↔
      Producers norm (fun a b => R (.keep (.keep a)) (.keep (.keep b))) := by
  have once := dropHost second closed0
  exact (hostIff second closed0).trans
    ((hostIff first once).trans (sparseIff norm (dropHost first once)))

#assert_proof_axioms sparseIff
#assert_proof_axioms bothHosts
#print axioms bothHosts
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
