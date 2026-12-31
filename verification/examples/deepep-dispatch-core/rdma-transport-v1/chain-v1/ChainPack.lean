import ChainTime
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

abbrev Row := ByteIx → Nat

-- The final eight bytes are padding. Decoding cannot observe them.
def wordAt (bytes : Row) (base : Nat) (ok : base+4 ≤ 1576) :=
  Nvl.decode fun i => bytes ⟨base+i.val,by omega⟩

def unpack (bytes : Row) : F → Nat
  | .x w => wordAt bytes (4*w.val) (by omega)
  | .domain => wordAt bytes 1536 (by decide)
  | .mask => wordAt bytes 1540 (by decide)
  | .idx k => wordAt bytes (1544+4*k.val) (by omega)
  | .weight k => wordAt bytes (1560+4*k.val) (by omega)

abbrev Source := D → Nat → Nat → Nat

-- The second argument of Source is the original token, not the absolute
-- RDMA ticket. Each destination may use its own expert interval.
def fields (s : D) (u : Nat → Nat) : F → Nat
  | .x w => Nvl.decode (fun i => u (4*w.val+i.val))
  | .domain => s.val
  | .mask => Nvl.Pack.mask u
  | .idx k => u (1544+k.val)
  | .weight k => u (1548+k.val)

def sender (src : Source) (lo experts : Reader → Nat) (r : Reader) : Input :=
  ⟨fun s t => fields s (src s t),lo r,experts r⟩

def packed (s : D) (u : Nat → Nat) (pad : Row) : Row :=
  fun b => if b.val < 1576 then Nvl.Pack.wire s u b.val else pad b

namespace Packed
open Nvl.Pack
variable (s : D) (u : Nat → Nat) (pad : Row)

theorem atWord (base : Nat) (ok : base+4 ≤ 1576) :
    wordAt (packed s u pad) base ok = Nvl.decode (fun i => wire s u (base+i.val)) := by
  apply congrArg Nvl.decode
  funext i
  simp only [packed,ite_eq_left (show base+i.val < 1576 by omega)]

theorem domain : unpack (packed s u pad) .domain = s.val := by
  rw [unpack,atWord]
  refine Eq.trans ?_ (word s.val (by omega))
  apply congrArg Nvl.decode
  funext i
  simp only [wire,ite_eq_right (show ¬1536+i.val<1536 by omega),
    ite_eq_left (show 1536+i.val<1540 by omega),Nat.add_sub_cancel_left]

theorem masked (h : Legal false u) : unpack (packed s u pad) .mask = mask u := by
  rw [unpack,atWord]
  refine Eq.trans ?_ (word (mask u) (Nat.lt_trans (flags h).1 (by decide)))
  apply congrArg Nvl.decode
  funext i
  simp only [wire,ite_eq_right (show ¬1540+i.val<1536 by omega),
    ite_eq_right (show ¬1540+i.val<1540 by omega),
    ite_eq_left (show 1540+i.val<1544 by omega),Nat.add_sub_cancel_left]

theorem hidden (w : XWord) : unpack (packed s u pad) (.x w) = fields s u (.x w) := by
  rw [unpack,atWord,fields]
  apply congrArg Nvl.decode
  funext i
  simp only [wire,ite_eq_left (show 4*w.val+i.val<1536 by omega)]

theorem idx (k : K) : unpack (packed s u pad) (.idx k) = u (1544+k.val)%4294967296 := by
  rw [unpack,atWord]
  exact topWord s u k false

theorem weight (h : Legal false u) (k : K) :
    unpack (packed s u pad) (.weight k) = u (1548+k.val) := by
  rw [unpack,atWord]
  exact (topWord s u k true).trans (Nat.mod_eq_of_lt (h.2.2 rfl _ k.isLt).2)

theorem flags (h : Legal false u) (r : Reader) :
    (unpack (packed s u pad) .mask).testBit r.val = true ↔ u (1536+r.val)=1 := by
  rw [masked s u pad h]
  exact (Nvl.Pack.flags h).2 r
end Packed

namespace Channel
variable (a : Channel)
structure Packing where
  value : D → Nat → Row
  mask : ∀ s (i : a.T s), unpack (value s i) .mask = (get a.p s i).mask
  input : Reader → Input
  legal : ∀ r, Q.legal (input r) (a.queue r)
  link : ∀ r (j : (a.queue r).I) f, let x := a.selectedAt r j
    unpack (value x.1 x.2) f = Q.wire (input r) (a.queue r) j f

def maskFor (s : D) (t : Nat) :=
  ((a.p s).find? (fun x => x.token == t)).getD default |>.mask

def packable := ∀ s (i : a.T s), let x := get a.p s i
  x.mask < 256 ∧ a.maskFor s x.token = x.mask

instance : Decidable a.packable := by unfold packable;dsimp only;infer_instance

def admissible (src : Source) :=
  ∀ s (i : a.T s), Nvl.Pack.Legal false (src s (get a.p s i).token)
def aligned (src : Source) :=
  ∀ s (i : a.T s), Nvl.Pack.mask (src s (get a.p s i).token) = (get a.p s i).mask

namespace Packing
variable {a} (h : a.Valid) (src : Source) (legal : a.admissible src)
    (matchMasks : a.aligned src) (lo experts : Reader → Nat)

include h legal in
theorem selected (r : Reader) (j : (a.queue r).I) :
    Nvl.Pack.Legal false (src ((a.queue r).src j) ((a.queue r).token j)) := by
  obtain ⟨lt,_,s,t⟩ := (h.route r).position j
  have v := legal _ ⟨_,lt⟩
  change Nvl.Pack.Legal false
    (src (a.selectedAt r j).1 (get a.p (a.selectedAt r j).1 (a.selectedAt r j).2).token) at v
  change (a.selectedAt r j).1 = _ at s
  change (get a.p (a.selectedAt r j).1 (a.selectedAt r j).2).token = _ at t
  rwa [t,s] at v

include h legal matchMasks in
theorem flags (s : D) (i : a.T s) (r : Reader) :
    src s (get a.p s i).token (1536+r.val) = 1 ↔
      ∃ j : (a.queue r).I, a.selectedAt r j=(s,i.val) := by
  rw [← (Nvl.Pack.flags (legal s i)).2 r,matchMasks s i]
  exact Iff.trans ⟨fun eq => ⟨i.isLt,eq⟩,fun v => v.2⟩ ((h.route r).issued s i)

def buildWith (h : a.Valid) (src : Source) (legal : a.admissible src)
    (matchMasks : a.aligned src) (lo experts : Reader → Nat) (padding : D → Nat → Row) :
    a.Packing where
  value s i := packed s (src s (get a.p s i).token) (padding s i)
  mask s i := (Packed.masked _ _ _ (legal s i)).trans (matchMasks s i)
  input := sender src lo experts
  legal r j k := ((selected h src legal r j).2.2 rfl _ k.isLt).1
  link r j f := by
    dsimp only [selectedAt]
    obtain ⟨_,_,s,t⟩ := (h.route r).position j
    rw [t,s]
    have leg := selected h src legal r j
    cases f with
    | x w => exact Packed.hidden _ _ _ w
    | domain => exact Packed.domain _ _ _
    | mask => exact Packed.masked _ _ _ leg
    | idx k => exact Packed.idx _ _ _ k
    | weight k => exact Packed.weight _ _ _ leg k

def build (h : a.Valid) (src : Source) (legal : a.admissible src)
    (matchMasks : a.aligned src) (lo experts : Reader → Nat) : a.Packing :=
  buildWith h src legal matchMasks lo experts (fun _ _ _ => 0)

-- A non-vacuity witness, not a claim about the sampled payload. Put the
-- token into X, assemble the eight flag bytes from the observed mask, and
-- use -1 for absent experts. The general buildWith admits arbitrary legal
-- X, flags, signed IDs and weight bits and does not constrain row padding.
def seed (s : D) (t m b : Nat) :=
  if b < 1536 then (t+b+s.val)%256
  else if b < 1544 then m / 2^(b-1536) % 2
  else if b < 1548 then Nvl.Pack.invalid else 0

theorem seedLegal (s : D) (t m : Nat) : Nvl.Pack.Legal false (seed s t m) := by
  constructor
  · intro b hb
    rw [seed,ite_eq_left hb]
    exact Nat.mod_lt _ (by decide)
  constructor
  · intro i hi
    rw [seed,ite_eq_right (by omega),ite_eq_left (by omega)]
    omega
  · intro _ k hk
    constructor
    · left
      rw [seed,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    · rw [seed,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      decide

theorem seedMask (s : D) (t m : Nat) (lt : m < 256) :
    Nvl.Pack.mask (seed s t m) = m := by
  change m / 1 % 2 + 2*(m / 2 % 2) + 4*(m / 4 % 2) + 8*(m / 8 % 2) +
    16*(m / 16 % 2) + 32*(m / 32 % 2) + 64*(m / 64 % 2) + 128*(m / 128 % 2) = m
  omega

def initial (a : Channel) : Source := fun s t => seed s t (a.maskFor s t)

theorem initialLegal (a : Channel) : a.admissible (initial a) :=
  fun _ _ => seedLegal _ _ _

theorem initialMask (ok : a.packable) : a.aligned (initial a) := by
  intro s i
  obtain ⟨lt,eq⟩ := ok s i
  unfold initial
  rw [eq]
  exact seedMask _ _ _ lt

def witness (h : a.Valid) (ok : a.packable) : a.Packing :=
  build h (initial a) (initialLegal a) (initialMask ok) Fin.val (fun _ => 1)

theorem nonempty (h : a.Valid) (ok : a.packable) : Nonempty a.Packing :=
  ⟨witness h ok⟩

#assert_proof_axioms Packed.flags
#assert_proof_axioms flags
#assert_proof_axioms nonempty
end Packing
end Channel
end CommVerify.DeepEP.Normal.Chain
