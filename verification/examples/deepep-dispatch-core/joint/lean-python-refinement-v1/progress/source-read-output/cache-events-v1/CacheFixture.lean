import CacheBridge
import DispatchLayout

namespace N9.Handoff.Cache.Fixed
open JointReceiver

def masks (s d : Fin 2) := Fixture.routes s d ++
  if s = 0 then
    if d = 0 then [129,1,128,1,0,1,1,0] else [0,1,1,0,1,1,0,0]
  else if d = 0 then [128,129,128,128,1,128,129,128] else [1,0,128,0,1,0,1,129]

def part (ts : List Nat) (c : Fin 2) :=
  let chunk := (ts.length+1)/2
  if c = 0 then ts.take chunk else ts.drop chunk

theorem partition (ts : List Nat) : part ts 0 ++ part ts 1 = ts := by
  simp [part]

def domain (s d c : Fin 2) : List Image :=
  let route := masks s d
  let ids := (part (List.range route.length) c).filter fun t => route.getD t 0 != 0
  ids.zipIdx.map fun (t,i) => ⟨s,t,route.getD t 0,i⟩

def split (d : Fin 2) (r : Fin 8) : Split := fun c => targets (fun s => domain s d c) r

def countThrough (s d c : Fin 2) := (domain s d 0).length +
  if c = 0 then 0 else (domain s d 1).length

def offset (s d c : Fin 2) :=
  (if s = 0 then 0 else countThrough 0 d 1) + (if c = 0 then 0 else countThrough s d 0)

def hits (s d : Fin 2) (r : Fin 8) :=
  (List.range 17).filter fun t => ((masks s d).getD t 0).testBit r.val

set_option maxHeartbeats 6000000 in
theorem channelOrder (s d : Fin 2) (r : Fin 8) :
    ((split d r 0 s ++ split d r 1 s).map Image.token) = hits s d r := by
  decide +revert +kernel

theorem count :
    ((List.finRange 2).flatMap fun d =>
      (List.finRange 8).map fun r => (flat (split d r)).length).sum = 75 := by
  decide +kernel

-- The handles store indices in int32 units. Only form an address when
-- a real inspection for this source/channel exists. No cached access.
def cell (cached : Bool) (base i r : Nat) : Option Nat :=
  if cached then none else some ((base+i)*8+r)

theorem guarded (base i r : Nat) :
    cell true base i r = none ∧ cell false base i r = some (base*8+r+i*8) := by
  simp [cell]; omega

theorem inRange (s d c : Fin 2) {i : Nat} (valid : i < (domain s d c).length) (r : Fin 8) :
    (offset s d c+i)*8+r.val < (countThrough 0 d 1 + countThrough 1 d 1)*8 := by
  rcases source_cases s with rfl | rfl <;> rcases source_cases c with rfl | rfl <;>
    simp [offset,countThrough] <;> omega

open N9.Handoff.Fixed (scaled u32)
def experts (s : Fin 2) (t : Nat) :=
  (List.range 16).filter fun i =>
    ((masks s (if i < 8 then 0 else 1)).getD t 0).testBit (i%8)

def values (e : Nat) : Source where
  payload s t i :=
    if i < 512 then ⟨1+(e*71 + Fixture.sourceRank s*17 + t*7 + i)%251,by omega⟩
    else ⟨byteAt (scaled (e*1024 + Fixture.sourceRank s*100 + t*4 + (i-512)/4 + 1) 0)
      ((i-512)%4),by unfold byteAt; omega⟩
  index s t k := u32 ((experts s t)[k]?.getD 4294967295)
  weight _ _ k := u32 (scaled (k+1) 3)

theorem fits (s : Fin 2) (t : Fin 17) : (experts s t.val).length ≤ 4 := by decide +revert +kernel

def indices (d : Fin 2) (r : Fin 8) (c : Fin 2) (xs : List Image) :=
  ((place (split d r c) (xs.filter (keep r))).entries.map Prod.snd).map (embed (split d r) c)

def Scan (d : Fin 2) (r : Fin 8) (c : Fin 2) (xs : List Image) (rows : List Nat) :=
  (∀ s, fromSource s xs = domain s d c) ∧
  (∀ i ∈ xs, (domain i.source d c)[i.ordinal]? = some i ∧ i.mask < 4294967296) ∧
  indices d r c xs = rows

instance (d : Fin 2) (r : Fin 8) (c : Fin 2) (xs : List Image) (rows : List Nat) :
    Decidable (Scan d r c xs rows) := by unfold Scan; infer_instance

#assert_proof_axioms guarded
#assert_proof_axioms inRange
#assert_proof_axioms channelOrder
#assert_proof_axioms count
end N9.Handoff.Cache.Fixed
