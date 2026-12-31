import ECFieldsDirect

/-! Consequences for existing RF observations, with no substitution of
a reference execution and no appeal to equality of event identities
from equality of data bits. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace EveningC.Fields
open CommVerify.DeepEP.Normal hiding D Input Lane
open CommVerify.EventGraph
open Q1.Progress Q1.Progress.Output
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open Nvl.Pack (octet widen signed spec)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Direct.Bytes B d} {E A : Type} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {x : Direct.Row v d n}
  (h : Direct.Observed X m a x)
include h

theorem observedBytes (u : Use) (z : Fin 4) :
    octet (X.readValue (m.read x (.rdma u.field))) z.val = packet a x (byte u.field z) ∧
    octet (X.readValue (m.read x (.slot u))) z.val = packet a x (byte u.field z) :=
  ⟨wireByte (h.rdma u.field) z,wireByte (h.slot u) z⟩

theorem retainedByte (f : F) (plain : ∀ k, f ≠ .idx k ∧ f ≠ .weight k) (z : Fin 4) :
    octet (X.readValue (m.read x (.output f))) z.val = packet a x (byte f z) :=
  wireByte ((h.output f).trans (passthrough a x f plain)) z

theorem hiddenOutput (w : XWord) (z : Fin 4) :
    octet (X.readValue (m.read x (.tile w))) z.val = source a x (4*w.val+z.val) ∧
    octet (X.readValue (m.read x (.output (.x w)))) z.val = source a x (4*w.val+z.val) := by
  have eq : packet a x (byte (.x w) z) = source a x (4*w.val+z.val) :=
    hiddenByte x.item.source (source a x) (a.pad x.item.source (x.item.key B).2) w z
  exact ⟨(wireByte (h.tile w) z).trans eq,
    (retainedByte h (.x w) (fun _ => by simp) z).trans eq⟩

theorem headerOutput (l : CommVerify.DeepEP.Normal.Lane) :
    X.readValue (m.read x (.output .domain)) = X.readValue (m.read x (.slot (.domain l))) ∧
    X.readValue (m.read x (.output .mask)) = X.readValue (m.read x (.slot (.mask l))) ∧
    X.readValue (m.read x (.output .domain)) = x.item.source.val ∧
    X.readValue (m.read x (.output .mask)) = (B.mask x.item.source d (x.item.key B).2).val ∧
    source a x (1536+x.r.val) = 1 := by
  have dom := ((h.output .domain).trans (passthrough a x .domain
    (fun _ => by simp))).trans (h.slot (.domain l)).symm
  have mask := ((h.output .mask).trans (passthrough a x .mask
    (fun _ => by simp))).trans (h.slot (.mask l)).symm
  obtain ⟨sourceAt,maskAt,on⟩ := h.metadata l
  rw [h.slot] at on
  exact ⟨dom,mask,dom.trans sourceAt,mask.trans maskAt,
    (Chain.Packed.flags x.item.source (source a x) (a.pad x.item.source (x.item.key B).2)
      (sourceLegal a x) x.r).mp on⟩

theorem topOutput (k : K) (fit : a.lo x.r + a.experts x.r < 2147483648) :
    widen (X.readValue (m.read x (.slot (.idx k)))) = source a x (1544+k.val) ∧
    X.readValue (m.read x (.slot (.weight k))) = source a x (1548+k.val) ∧
    (signed (X.readValue (m.read x (.output (.idx k)))),
      X.readValue (m.read x (.output (.weight k)))) =
    spec (a.lo x.r) (a.experts x.r)
      (signed (source a x (1544+k.val))) (source a x (1548+k.val)) := by
  simp only [h.slot,h.output,Use.field]
  exact ⟨(topWire a x k).2.1,(topWire a x k).2.2,signedTop a x k fit⟩

#assert_proof_axioms observedBytes
#assert_proof_axioms retainedByte
#assert_proof_axioms hiddenOutput
#assert_proof_axioms headerOutput
#assert_proof_axioms topOutput
#print axioms hiddenOutput
#print axioms topOutput
end EveningC.Fields
