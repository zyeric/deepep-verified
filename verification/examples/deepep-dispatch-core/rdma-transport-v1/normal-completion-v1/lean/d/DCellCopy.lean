import DSource
import DInsertion

/-! Lift C's private events into the common execution using the existing
tagged injection. Tags and wait coverage are transported, never invented.
A competing writer must first be shown to belong to the same address
space before using the original coverage proof. -/
namespace Q1.Progress.Output.Dispatch.Boundary
open CommVerify.EventGraph CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {g : Graph} (p : Boundary g) (a : Graph)
    (w : EveningC.Gear v d n a.E a.A)

def copiedTag : (Collate.graph g a).E → Option EveningC.Group
  | ⟨true,z⟩ => w.tag z
  | ⟨false,_⟩ => none

def gear (g : Graph) : EveningC.Gear v d n (Collate.graph g a).E (Collate.graph g a).A where
  addr c r f := ⟨true,w.addr c r f⟩
  fill x f := Collate.cells g a (w.fill x f)
  pull x f := Collate.cells g a (w.pull x f)
  ready x := Collate.cells g a (w.ready x)
  fire x := Collate.cells g a (w.fire x)
  drain x := Collate.cells g a (w.drain x)
  publish x := Collate.cells g a (w.publish x)
  consume x := Collate.cells g a (w.consume x)
  finish x := Collate.cells g a (w.finish x)
  tag := copiedTag (g := g) a w
  job := w.job

theorem mappedLink {i j} (h : Direct.Link a.p a.x i j) :
    Direct.Link (p.woven a).p (p.woven a).x (Collate.cells g a i) (Collate.cells g a j) :=
  (p.order a).link (Union.link (Collate.pair g a) Collate.tier true h)

theorem buffer (h : EveningC.Buffer a.p a.x w) :
    EveningC.Buffer (p.woven a).p (p.woven a).x (gear a w g) where
  load := h.load
  store := h.store
  regular := h.regular
  fromTile x f := congrArg (Sigma.mk true) (h.fromTile x f)
  toTile x f := congrArg (Sigma.mk true) (h.toTile x f)
  cover := by
    rintro x f ⟨i,z⟩ wr loc
    have tag : i = true := congrArg Sigma.fst loc
    subst i
    rcases h.cover x f z wr (eq_of_heq (Sigma.mk.inj loc).2) with hi|⟨y,owner,eq⟩|co|after
    · exact .inl hi
    · exact .inr (.inl ⟨y,owner,congrArg (Collate.cells g a) eq⟩)
    · exact .inr (.inr (.inl (.both co)))
    · exact .inr (.inr (.inr (.inl (.inr (.both after)))))

variable {w} {m : Direct.Map v d n a.E a.A}
theorem flight (h : EveningC.Capture a.p a.x m w) :
    EveningC.Capture (p.woven a).p (p.woven a).x
      (Union.mapping (Collate.pair g a) true m) (gear a w g) where
  cold := h.cold
  ok := (p.woven a).ok
  buffer := p.buffer a w h.buffer
  visit := h.visit
  tagged := h.tagged
  waited := h.waited
  write := h.write
  inbound x f := p.mappedLink a (h.inbound x f)
  arrived x f := p.mappedLink a (h.arrived x f)
  issued x := p.mappedLink a (h.issued x)
  reads x f := p.mappedLink a (h.reads x f)
  returns x f done := p.mappedLink a (h.returns x f done)
  again x y i j l r own lt f := p.mappedLink a (h.again x y i j l r own lt f)

#assert_proof_axioms mappedLink
#assert_proof_axioms buffer
#assert_proof_axioms flight
#print axioms flight
end Q1.Progress.Output.Dispatch.Boundary
