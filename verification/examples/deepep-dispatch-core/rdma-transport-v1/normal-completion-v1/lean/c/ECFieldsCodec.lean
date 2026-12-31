import ECFields

/-! Field equality and byte equality coincide *on the semantic interval*
for byte-valued records. Receiver dependencies are derived from Q.compute.
They describe value flow, not a license to drop a physical access. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace EveningC.Fields
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

def Sized (x : Chain.Row) := ∀ b : Chain.ByteIx, b.val < 1576 → x b < 256

theorem packSized (s : D) {u : Nat → Nat} (a : Chain.Row) (h : Nvl.Pack.Legal false u) :
    Sized (Chain.packed s u a) := by
  intro b hb
  rw [Chain.packed,ite_eq_left hb,Nvl.Pack.wire]
  split
  · rename_i hx
    exact h.1 _ hx
  · split
    · exact Nat.mod_lt _ (by decide : 0 < 256)
    · split <;> exact Nat.mod_lt _ (by decide : 0 < 256)

theorem inverse {v : Fin 4 → Nat} (ok : ∀ i, v i < 256) (i : Fin 4) :
    Nvl.Pack.octet (Nvl.decode v) i.val = v i := by
  have a := ok 0
  have b := ok 1
  have c := ok 2
  have d := ok 3
  have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases4 i with rfl|rfl|rfl|rfl
  · change Nvl.decode v / 1 % 256 = v 0
    unfold Nvl.decode
    omega
  · change Nvl.decode v / 256 % 256 = v 1
    unfold Nvl.decode
    omega
  · change Nvl.decode v / 65536 % 256 = v 2
    unfold Nvl.decode
    omega
  · change Nvl.decode v / 16777216 % 256 = v 3
    unfold Nvl.decode
    omega

theorem wordFits {x : Chain.Row} (ok : Sized x) (f : F) :
    Chain.unpack x f < 4294967296 := by
  have a := ok _ (useful f 0)
  have b := ok _ (useful f 1)
  have c := ok _ (useful f 2)
  have d := ok _ (useful f 3)
  rw [← decode]
  simp only [Nvl.decode]
  omega

theorem unpackByte {x : Chain.Row} (ok : Sized x) (f : F) (i : Fin 4) :
    Nvl.Pack.octet (Chain.unpack x f) i.val = x (byte f i) := by
  rw [← decode]
  exact inverse (fun z => ok _ (useful f z)) i

theorem exactRegion {x y : Chain.Row} (hx : Sized x) (hy : Sized y) :
    Chain.unpack x = Chain.unpack y ↔ ∀ b : Chain.ByteIx, b.val < 1576 → x b = y b := by
  refine ⟨?_,samePayload⟩
  intro eq b hb
  obtain ⟨f,i,rfl⟩ := (covered b).mpr hb
  rw [← unpackByte hx f i,← unpackByte hy f i,eq]

/-- The slot operands needed to evaluate one receiver result. Domain and
mask use lane 0 for the emitted value. Scatter separately uses every
participating lane's own domain. The X operand comes from the private tile. -/
def slotInput : F → Use → Prop
  | .x _, _ => False
  | .domain, u => u = .domain 0
  | .mask, u => u = .mask 0
  | .idx k, u => u = .idx k
  | .weight k, u => u = .idx k ∨ u = .weight k

theorem locality (a : Input) {u v : Use → Nat} {x y : XWord → Nat} {f : F}
    (slot : ∀ z, slotInput f z → u z = v z) (tile : ∀ w, f = .x w → x w = y w) :
    Q.compute a u x f = Q.compute a v y f := by
  cases f with
  | x w => exact tile w rfl
  | domain => exact slot (.domain 0) rfl
  | mask => exact slot (.mask 0) rfl
  | idx k => rw [Q.compute,Q.compute,slot (.idx k) rfl]
  | weight k =>
    rw [Q.compute,Q.compute,slot (.idx k) (Or.inl rfl),slot (.weight k) (Or.inr rfl)]

/-- A single result can depend on a second wire field only in the
weight case. Whether that operand changes the result is data dependent. -/
def needs (f g : F) := g = f ∨ ∃ k, f = .weight k ∧ g = .idx k

theorem slotNeeds {f : F} {u : Use} (h : slotInput f u) : needs f u.field := by
  cases f with
  | x _ => exact False.elim h
  | domain =>
    change u = .domain 0 at h
    subst u
    exact .inl rfl
  | mask =>
    change u = .mask 0 at h
    subst u
    exact .inl rfl
  | idx k =>
    change u = .idx k at h
    subst u
    exact .inl rfl
  | weight k =>
    change u = .idx k ∨ u = .weight k at h
    rcases h with rfl|rfl
    · exact .inr ⟨k,rfl,rfl⟩
    · exact .inl rfl

theorem packetLocal (a : Input) {x y : Chain.Row} {f : F}
    (same : ∀ g, needs f g → ∀ i, x (byte g i) = y (byte g i)) :
    Q.compute a (fun z => Chain.unpack x z.field) (fun w => Chain.unpack x (.x w)) f =
    Q.compute a (fun z => Chain.unpack y z.field) (fun w => Chain.unpack y (.x w)) f :=
  locality a (fun _ h => fixed (same _ (slotNeeds h)))
    (fun _ eq => fixed (same _ (.inl eq.symm)))

#assert_proof_axioms packSized
#assert_proof_axioms inverse
#assert_proof_axioms wordFits
#assert_proof_axioms unpackByte
#assert_proof_axioms exactRegion
#assert_proof_axioms locality
#assert_proof_axioms slotNeeds
#assert_proof_axioms packetLocal
#print axioms exactRegion
#print axioms packetLocal
end EveningC.Fields
