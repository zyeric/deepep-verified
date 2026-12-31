import DRows

/-! Relate tagged whole-cell observations to the byte and receiver
projections, only at an actual shared Line. Agreement of observations
is weaker than equality of physical events. With one graph and shared
output addresses the final writer identity also follows. -/
namespace Q1.Progress.Output.Dispatch.Compare
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {g : Graph}
    {a : Direct.Bytes B d} {ch : D → Chain.Channel} {h : Ledger v n d ch}
    {E A : Type} {P : Program E A Nat} {Y : Execution E Nat} {m : Direct.Map v d n E A}
    {z : PortView g a h} {x : Direct.Row v d n} {j : (DLayout.plan a h.layout).Event x.r}
    {t : Clocks}

def raw (z : PortView g a h) {r} (j : (DLayout.plan a h.layout).Event r) :=
  Chain.unpack (fun b => g.x.readValue (z.capture.ingress j b))

structure Agreement (z : PortView g a h) (Y : Execution E Nat) (m : Direct.Map v d n E A)
    (x : Direct.Row v d n) (j : (DLayout.plan a h.layout).Event x.r) (t : Clocks) : Prop where
  same : z.Evidence x j t
  trace : ∀ w, Line v d x.r n x.item w → w = t
  source : ∀ s, Y.readsFrom (m.read x s) = m.writer x s
  rdma : ∀ f, Y.readValue (m.read x (.rdma f)) = raw z j f
  slot : ∀ u, Y.readValue (m.read x (.slot u)) =
    g.x.readValue (z.capture.ev j.1 x.r (.load j.2 u))
  tile : ∀ w, Y.readValue (m.read x (.tile w)) =
    g.x.readValue (z.capture.ev j.1 x.r (.pull j.2 w))
  output : ∀ f, Y.readValue (m.read x (.output f)) =
    g.x.readValue (z.capture.ev j.1 x.r (.fetch j.2 f))

theorem unpack (row : z.Evidence x j t) : raw z j = a.wire x := by
  have all := funext (fun b => (row.data.rdma b).2)
  exact congrArg Chain.unpack all

theorem compare (cells : Direct.Binding v n a P Y m) (row : z.Evidence x j t) :
    Agreement z Y m x j t := by
  have vals := (cells.prefix x).values
  exact ⟨row,fun _ l => l.unique row.controls.line,vals.source,
    fun f => (vals.rdma f).trans (congrFun (unpack row).symm f),
    fun u => (vals.slot u).trans (row.data.queue u).2.symm,
    fun w => (vals.tile w).trans (row.data.staged w).2.symm,
    fun f => (vals.output f).trans (row.data.output f).2.symm⟩

theorem sameWriter {m : Direct.Map v d n g.E g.A}
    (cells : Direct.Binding v n a g.p g.x m) (row : z.Evidence x j t) (f : F)
    (shared : m.addr (Direct.cell x (.output f)) = z.capture.out j f) :
    m.writer x (.output f) = z.capture.ev j.1 x.r (.emit j.2 f) ∧
    g.x.readsFrom (m.read x (.output f)) =
      g.x.readsFrom (z.capture.ev j.1 x.r (.fetch j.2 f)) := by
  have location := (cells.prefix x).written f
  have eq := (z.capture.possible j f _ (cells.cells.emit x f)
    (location.trans shared)).resolve_right (cells.cells.regular x f)
  exact ⟨eq,((cells.prefix x).values.source (.output f)).trans
    (eq.trans (row.data.output f).1.symm)⟩

theorem sameHost {host : DHost.Host g.E} (cold : v.state 0 = Pair.initial B)
    (done : Done v n) (reader : DHost.Reader g.p g.x (z.capture.map v n d) host)
    (cells : Direct.Binding v n a P Y m) (x : Direct.Row v d n) (f : F) :
    g.x.readValue (DHost.sample host x f) = Y.readValue (m.read x (.output f)) :=
  (z.host cold done reader x f).value.trans ((cells.prefix x).values.output f).symm

#assert_proof_axioms unpack
#assert_proof_axioms compare
#assert_proof_axioms sameWriter
#assert_proof_axioms sameHost
#print axioms sameWriter
#print axioms compare
end Q1.Progress.Output.Dispatch.Compare
