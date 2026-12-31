import DEqualCut
import ECProvider

/-! Terminal cuts of one trace have the same row keys. Re-index concrete
events, preserving the original graph. No new witness for a writer, read
value or synchronization is chosen. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal CommVerify.EventGraph

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {d : D} {E A : Type}
  {P : Program E A Nat} {X : Execution E Nat}
  (x : Cut v n) (y : Cut v k)

/-- From new index k to the existing n. -/
def old (b : Direct.Row v d k) : Direct.Row v d n :=
  ⟨b.r,b.item,CompletedCuts.actual y.done.complete x.done.complete b.actual⟩

theorem roundtrip (b : Direct.Row v d k) : old y x (old x y b) = b := rfl

def mapped (m : Direct.Map v d n E A) : Direct.Map v d k E A :=
  ⟨m.addr,m.write,fun b => m.read (old x y b)⟩

def geared (w : EveningC.Gear v d n E A) : EveningC.Gear v d k E A where
  addr := w.addr
  fill b := w.fill (old x y b)
  pull b := w.pull (old x y b)
  ready b := w.ready (old x y b)
  fire b := w.fire (old x y b)
  drain b := w.drain (old x y b)
  publish b := w.publish (old x y b)
  consume b := w.consume (old x y b)
  finish b := w.finish (old x y b)
  tag := w.tag
  job b := w.job (old x y b)

variable {m : Direct.Map v d n E A} {w : EveningC.Gear v d n E A}

theorem rowAt {b : Direct.Row v d k} {i : Clocks} (h : EveningC.At b i) :
    EveningC.At (old x y b) i := CompletedCuts.observed y x h

theorem plane {t : Direct.Stage} (h : Direct.Plane P m t) :
    Direct.Plane P (mapped x y m) t := by
  refine ⟨fun b => h.reader (old x y b),fun b => h.writer (old x y b),
    fun b => h.regular (old x y b), fun b => h.load (old x y b),fun b => h.store (old x y b),?_⟩
  intro b z wr addr
  rcases h.cover (old x y b) z wr addr with init|⟨a,eq,same⟩
  · exact .inl init
  exact .inr ⟨old y x a,eq,same⟩

theorem buffer (h : EveningC.Buffer P X w) :
    EveningC.Buffer P X (geared x y w) := by
  refine ⟨fun b => h.load (old x y b),fun b => h.store (old x y b),
    fun b => h.regular (old x y b),fun b => h.fromTile (old x y b),
    fun b => h.toTile (old x y b),?_⟩
  intro b f z wr addr
  rcases h.cover (old x y b) f z wr addr with init|⟨a,own,eq⟩|other
  · exact .inl init
  · exact .inr (.inl ⟨old y x a,own,eq⟩)
  exact .inr (.inr other)

theorem flight (h : EveningC.Capture P X m w) :
    EveningC.Capture P X (mapped x y m) (geared x y w) where
  cold := h.cold
  ok := h.ok
  buffer := buffer x y h.buffer
  visit b := h.visit (old x y b)
  tagged b := h.tagged (old x y b)
  waited b := h.waited (old x y b)
  write b := h.write (old x y b)
  inbound b := h.inbound (old x y b)
  arrived b := h.arrived (old x y b)
  issued b := h.issued (old x y b)
  reads b := h.reads (old x y b)
  returns b := h.returns (old x y b)
  again a b i j l r := h.again (old x y a) (old x y b) i j (rowAt x y l) (rowAt x y r)

#assert_proof_axioms roundtrip
#assert_proof_axioms rowAt
#assert_proof_axioms plane
#assert_proof_axioms buffer
#assert_proof_axioms flight
end Q1.Progress.Output.Dispatch.W2
