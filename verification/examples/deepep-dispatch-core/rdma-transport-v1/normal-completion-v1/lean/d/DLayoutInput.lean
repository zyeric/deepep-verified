import DLayoutPlan

/-!
One host input supplies both domains.  The packed source format uses
bytes 1536 through 1543 for the destination mask.  X and the four original
expert IDs and weights are shared.  The raw source ignores those eight
placeholder positions.  Output IDs and weights still use each receiving
rank's expert interval.
-/
namespace Q1.Progress.Output.DLayout
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

structure SharedInput (B : Launch) where
  data : Chain.Source
  hidden : ∀ s t, t < B.length s → ∀ b, b < 1536 → data s t b < 256
  top : ∀ s t, t < B.length s → ∀ k, k < 4 →
    Nvl.Pack.admissible (data s t (1544+k)) ∧ data s t (1548+k) < 4294967296
  lo : D → R → Nat
  experts : D → R → Nat
  pad : D → S → Nat → Chain.Row

namespace SharedInput
variable {B : Launch} (x : SharedInput B)

def src (d : D) (s : S) (t b : Nat) :=
  if 1536 ≤ b ∧ b < 1544 then Chain.Channel.Packing.seed s t (B.mask s d t).val b
  else x.data s t b

theorem legal (d : D) (s : S) (t : Nat) (lt : t < B.length s) :
    Nvl.Pack.Legal false (x.src d s t) := by
  refine ⟨fun b hb => ?_,fun i hi => ?_,fun _ k hk => ?_⟩
  · rw [src,ite_eq_right (by omega)]
    exact x.hidden s t lt b hb
  · rw [src,ite_eq_left (by omega)]
    exact (Chain.Channel.Packing.seedLegal _ _ _).2.1 i hi
  · rw [src,ite_eq_right (by omega),src,ite_eq_right (by omega)]
    exact x.top s t lt k hk

theorem mask (d : D) (s : S) (t : Nat) :
    Nvl.Pack.mask (x.src d s t) = (B.mask s d t).val := by
  apply Eq.trans _ (Chain.Channel.Packing.seedMask s t _ (B.mask s d t).isLt)
  simp [Nvl.Pack.mask,src]

def bytes (d : D) : Direct.Bytes B d where
  src := x.src d
  lo := x.lo d
  experts := x.experts d
  pad := x.pad d
  legal := x.legal d
  matchesMask s t _ := x.mask d s t

theorem field (d : D) (r : R) (s : S) (t : Nat) (f : F) (nonmask : f ≠ .mask) :
    ((x.bytes d).input r).data s t f = Chain.fields s (x.data s t) f := by
  change Chain.fields s (x.src d s t) f = _
  cases f with
  | mask => contradiction
  | domain => rfl
  | x w =>
    change Nvl.decode (fun i => x.src d s t (4*w.val+i.val)) =
      Nvl.decode (fun i => x.data s t (4*w.val+i.val))
    apply congrArg Nvl.decode
    funext i
    rw [src,ite_eq_right (by omega)]
  | idx k =>
    change x.src d s t (1544+k.val) = x.data s t (1544+k.val)
    rw [src,ite_eq_right (by omega)]
  | weight k =>
    change x.src d s t (1548+k.val) = x.data s t (1548+k.val)
    rw [src,ite_eq_right (by omega)]

theorem common (d g : D) (r l : R) (s : S) (t : Nat) (f : F) (nonmask : f ≠ .mask) :
    ((x.bytes d).input r).data s t f = ((x.bytes g).input l).data s t f :=
  (x.field d r s t f nonmask).trans (x.field g l s t f nonmask).symm

/-- Stronger route coherence is separate from the input type.  The inputs
in the control model can request more than four recipients for a token. -/
def Routed : Prop :=
  ∀ s t, t < B.length s → ∀ d r,
    (B.mask s d t).val.testBit r.val = true ↔
      ∃ k : K, x.lo d r ≤ x.data s t (1544+k.val) ∧
        x.data s t (1544+k.val) < x.lo d r + x.experts d r

end SharedInput

/-- A destination list is computed from both masks, once per source token.
The two sources have independent token indices. -/
def ranksOf (mask : D → Fin 256) : List (D × R) :=
  (List.finRange 2).flatMap fun d =>
    ((List.finRange 8).filter (fun r => (mask d).val.testBit r.val)).map (fun r => (d,r))

def ranks (B : Launch) (s : S) (t : Nat) := ranksOf (fun d => B.mask s d t)

theorem member (B : Launch) (s : S) (t : Nat) (d : D) (r : R) :
    (d,r) ∈ ranks B s t ↔ (B.mask s d t).val.testBit r.val = true := by
  simp [ranks,ranksOf]

def lower (d : D) (r : R) := 32*d.val + 4*r.val

def expert (xs : List (D × R)) (k : Nat) :=
  match xs[k]? with
  | some (d,r) => lower d r + 1
  | none => Nvl.Pack.invalid

theorem expertLegal (xs : List (D × R)) (k : Nat) : Nvl.Pack.admissible (expert xs k) := by
  unfold expert Nvl.Pack.admissible
  split
  · have fits : ∀ d : D, ∀ r : R, lower d r + 1 < 2147483648 := by decide +kernel
    right
    exact fits _ _
  · exact .inl rfl

theorem localExpert (xs : List (D × R)) (k : Nat) (d : D) (r : R) :
    lower d r ≤ expert xs k ∧ expert xs k < lower d r + 4 ↔ xs[k]? = some (d,r) := by
  cases eq : xs[k]? with
  | none =>
    simp [expert,eq,lower,Nvl.Pack.invalid]
    omega
  | some y =>
    rcases y with ⟨g,u⟩
    simp only [expert,eq]
    have exactPair : ∀ a : D, ∀ b : R, ∀ x : D, ∀ y : R,
        lower a b ≤ lower x y + 1 ∧ lower x y + 1 < lower a b + 4 ↔
          some (x,y) = some (a,b) := by decide +kernel
    exact exactPair d r g u

/-- X is a diagnostic 32-bit word.  Source parity is retained on wrap.
Token uniqueness for the same word requires the bound in `tagKey`. -/
def tag (s : S) (t : Nat) (w : XWord) := (2*(t+w.val)+s.val)%4294967296

def seedData (B : Launch) (s : S) (t b : Nat) :=
  if b < 1536 then Nvl.Pack.octet ((2*(t+b/4)+s.val)%4294967296) (b%4)
  else if b < 1548 then expert (ranks B s t) (b-1544)
  else 1056964608 + (b-1548)

theorem seedId (B : Launch) (s : S) (t : Nat) (k : K) :
    seedData B s t (1544+k.val) = expert (ranks B s t) k.val := by
  rw [seedData,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

def seed (B : Launch) : SharedInput B where
  data := seedData B
  hidden s t _ b hb := by
    rw [seedData,ite_eq_left hb,Nvl.Pack.octet]
    exact Nat.mod_lt _ (by decide)
  top s t _ k hk := by
    constructor
    · exact (seedId B s t ⟨k,hk⟩).symm ▸ expertLegal (ranks B s t) k
    · rw [seedData,ite_eq_right (by omega),ite_eq_right (by omega)]
      omega
  lo := lower
  experts _ _ := 4
  pad d s t b := (2*t+s.val+4*d.val+b.val)%256

theorem seedWord (B : Launch) (d : D) (r : R) (s : S) (t : Nat) (w : XWord) :
    Q.spec (((seed B).bytes d).input r) s t (.x w) = tag s t w := by
  change (((seed B).bytes d).input r).data s t (.x w) = _
  rw [(seed B).field _ _ _ _ _ (by intro bad; contradiction)]
  apply Eq.trans _ (Nvl.Pack.word (tag s t w) (Nat.mod_lt _ (by decide)))
  change Nvl.decode (fun i => seedData B s t (4*w.val+i.val)) = _
  apply congrArg Nvl.decode
  funext i
  rw [seedData,ite_eq_left (by omega),show (4*w.val+i.val)/4 = w.val by omega,
    show (4*w.val+i.val)%4 = i.val by omega]
  rfl

theorem tagSource {s u : S} {t i : Nat} {w z : XWord}
    (eq : tag s t w = tag u i z) : s = u := by
  unfold tag at eq
  exact Fin.ext (by omega)

theorem tagKey {s u : S} {t i : Nat} (w : XWord)
    (ht : t < 2147483648) (hi : i < 2147483648) :
    tag s t w = tag u i w ↔ (s,t) = (u,i) := by
  constructor
  · intro eq
    have same := tagSource eq
    subst u
    unfold tag at eq
    exact Prod.ext rfl (by omega)
  · rintro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl

theorem tagLane (s : S) (t : Nat) (w z : XWord) :
    tag s t w = tag s t z ↔ w = z := by
  constructor
  · intro eq
    unfold tag at eq
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

/-- Up to four selected ranks, each destination is exactly an interval
hit of an original expert.  Only the first four can be encoded otherwise. -/
theorem seedRouted (B : Launch)
    (capacity : ∀ s t, t < B.length s → (ranks B s t).length ≤ 4) :
    (seed B).Routed := by
  intro s t lt d r
  rw [← member]
  constructor
  · intro yes
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem yes
    let k : K := ⟨i,Nat.lt_of_lt_of_le hi (capacity s t lt)⟩
    refine ⟨k,?_⟩
    change lower d r ≤ seedData B s t (1544+k.val) ∧
      seedData B s t (1544+k.val) < lower d r + 4
    rw [seedId,localExpert]
    exact (List.getElem?_eq_getElem hi).trans (congrArg some eq)
  · rintro ⟨k,hit⟩
    change lower d r ≤ seedData B s t (1544+k.val) ∧
      seedData B s t (1544+k.val) < lower d r + 4 at hit
    rw [seedId,localExpert] at hit
    exact List.mem_of_getElem? hit

theorem pair7 (B : Launch) (s : S) (t : Nat) (mask : ∀ d, B.mask s d t = 128) :
    ranks B s t = [(0,7),(1,7)] := by
  rw [ranks,funext mask]
  decide +kernel

theorem routed7 (B : Launch) (mask : ∀ s d t, t < B.length s → B.mask s d t = 128) :
    (seed B).Routed := by
  apply seedRouted
  intro s t lt
  rw [pair7 B s t (fun d => mask s d t lt)]
  decide

#assert_proof_axioms SharedInput.legal
#assert_proof_axioms SharedInput.mask
#assert_proof_axioms SharedInput.field
#assert_proof_axioms SharedInput.common
#assert_proof_axioms member
#assert_proof_axioms expertLegal
#assert_proof_axioms localExpert
#assert_proof_axioms seedId
#assert_proof_axioms seedWord
#assert_proof_axioms tagSource
#assert_proof_axioms tagKey
#assert_proof_axioms tagLane
#assert_proof_axioms seedRouted
#assert_proof_axioms pair7
#assert_proof_axioms routed7
#print axioms SharedInput.common
#print axioms seedWord
#print axioms tagKey
#print axioms seedRouted
#print axioms routed7
end Q1.Progress.Output.DLayout
