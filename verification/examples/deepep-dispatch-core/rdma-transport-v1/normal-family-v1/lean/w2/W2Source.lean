import W2Rows
import DSource

/-! Re-establish memory from the old operation-level premises. Scatter
is recomputed from the real domain reads at the new cut. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000
variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {d : D} {E A : Type}
  {P : Program E A Nat} {X : Execution E Nat}
  (x : Cut v n) (y : Cut v k)
  {m : Direct.Map v d n E A} {w : EveningC.Gear v d n E A}
  {a : Direct.Bytes B d}

theorem handoffs (h : EveningC.Handoffs P X m w) :
    EveningC.Handoffs P X (mapped x y m) (geared x y w) where
  input b i l := h.input (old x y b) i (rowAt x y l)
  reuseInput b c i j l r :=
    h.reuseInput (old x y b) (old x y c) i j (rowAt x y l) (rowAt x y r)
  deposit b := h.deposit (old x y b)
  ready b i l := by
    cases h.ready (old x y b) i (rowAt x y l) with
    | full cv complete send observe => exact .full cv complete send observe
    | independent written => exact .independent written
  beginRead b := h.beginRead (old x y b)
  endRead b := h.endRead (old x y b)
  reusePeer b c i j l r :=
    h.reusePeer (old x y b) (old x y c) i j (rowAt x y l) (rowAt x y r)
  receiverFill b := h.receiverFill (old x y b)
  receiverRead b := h.receiverRead (old x y b)
  reuseTile b c := h.reuseTile (old x y b) (old x y c)
  result b := h.result (old x y b)
  hidden b := h.hidden (old x y b)
  scalar b := h.scalar (old x y b)

theorem memory (h : Direct.Binding v n a P X m) :
    Direct.Memory h.cold P X (mapped x y m) := by
  let h0 := h.cells
  refine ⟨fun f => plane x y (h0.rdma f),fun t => plane x y (h0.slot t),
    fun b => plane x y (h0.tile b),fun b => h0.fetch (old x y b),
    fun b => h0.destination (old x y b),fun b => h0.emit (old x y b),
    fun b => h0.regular (old x y b),?_,h0.unique,?_⟩
  · intro b f
    refine ⟨0,b.item.row B d b.r,Direct.position h.cold ?_ b,(h.prefix (old x y b)).written f⟩
    intro z
    exact ((h.prefix (old x y z)).values.metadata 0).1
  · intro r i f z wr addr
    rcases h0.writers r i f z wr addr with init|⟨b,g,eq⟩
    · exact .inl init
    exact .inr ⟨old y x b,g,eq⟩

theorem provider (h : EveningC.Provider v n a P X m w) :
    EveningC.Provider v k a P X (mapped x y m) (geared x y w) where
  flight := flight x y h.flight
  memory := memory x y h.binding
  links := handoffs x y h.links
  effects := ⟨fun b => h.effects.pack (old x y b),fun b => h.effects.transmit (old x y b),
    fun b => h.effects.stage (old x y b),fun b => h.effects.emit (old x y b)⟩

def source {u : DLayout.SharedInput B} (s : Entrance.Source v n u) : Entrance.Source v k u where
  g := s.g
  m d := mapped x y (s.m d)
  w d := geared x y (s.w d)
  provider d := provider x y (s.provider d)

#assert_proof_axioms handoffs
#assert_proof_axioms memory
#assert_proof_axioms provider
#assert_proof_axioms source
end Q1.Progress.Output.Dispatch.W2
