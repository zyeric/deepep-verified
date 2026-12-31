import PulseChoices
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape
variable (s : Shape)

def arg (j : Nat) (k : Fin 4) := (s.row j).args[k.val]?.getD (0,0)
def payload (j : Nat) (c : Col) :=
  let r := s.row j
  let a := s.arg j ⟨(c.val-386)%4,by omega⟩
  if c.val = 0 then r.sent
  else if c.val < 384 then 0x40000000+1048576*(r.token/128)+512*(r.token%128)+c.val
  else if c.val = 384 then r.token/128 else if c.val = 385 then r.mask
  else if c.val < 390 then a.1%4294967296
  else if c.val < 394 then a.2 else 0

def result (X : Execution Op Nat) (j : Nat) (k : Fin 4) :=
  let raw := X.readValue (.load j (.idx k))
  let bits := X.readValue (.load j (.wt k))
  let id := Pack.localize (2*s.dst) 2 (Pack.widen raw)
  (id,Pack.filterWeight id bits)

def Inputs (s : Shape) :=
  ∀ j : Fin s.n, (s.row j).args.length = 4 ∧
    ∀ k : Fin 4, (s.arg j k).1 = Pack.invalid ∨ (s.arg j k).1 < 2147483648

instance : Decidable s.Inputs := by unfold Inputs;infer_instance

-- The slot projection ends at the receiver's reads. 'result' is
-- a value function, not a new store to a physically separate output.
def Received (s : Shape) (X : Execution Op Nat) :=
  ∀ j, j < s.n →
    let r := s.row j
    (∀ w : Fin 384, X.readValue (.load j (.x w)) =
      Fused.Plan.archiveWord (8*(r.token/128)) (r.token%128) w.val) ∧
    (∀ l, X.readValue (.load j (.header l 0)) = r.token/128 ∧
          X.readValue (.load j (.header l 1)) = r.mask) ∧
    ∀ k : Fin 4, let raw := (s.arg j k).1
      let id := Pack.localize (2*s.dst) 2 raw
      ((BitVec.ofNat 32 (X.readValue (.load j (.idx k)))).signExtend 64).toNat = raw ∧
      s.result X j k = (id,Pack.filterWeight id (s.arg j k).2)

end Shape

namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

theorem received (args : s.Inputs) {X old} (path : s.FitsRun s.payload old X) :
    s.Received X := by
  intro j hj
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bound,tag,_⟩ := h.hit j hj
  have data (v : Use) : X.readValue (.load j v) = s.payload j v.col :=
    (h.safe path j hj v).2.2.1
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro w
    rw [data]
    have width : w.val < 384 := w.isLt
    simp [Shape.payload,Use.col,Fused.Plan.archiveWord,width]
    split
    · omega
    rw [Nat.or_assoc,Nat.or_assoc,
      ← Nat.shiftLeft_add_eq_or_of_lt (show w.val < 2^9 by omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (show (((s.row j).token%128) <<< 9) + w.val < 2^17 by
        rw [Nat.shiftLeft_eq];omega),
      show (1073741824 : Nat) = 1 <<< 30 by decide,
      ← Nat.shiftLeft_add_eq_or_of_lt (i:=30) (a:=1)
        (show ((8*((s.row j).token/128)) <<< 17) + ((((s.row j).token%128) <<< 9) + w.val) < 2^30 by
          simp only [Nat.shiftLeft_eq];omega)]
    simp only [Nat.shiftLeft_eq]
    omega
  · intro l;rw [data,data];exact ⟨rfl,rfl⟩
  · intro k
    have col : ((386+k.val)-386)%4 = k.val := by omega
    have wt : ((390+k.val)-386)%4 = k.val := by omega
    have id : X.readValue (.load j (.idx k)) = (s.arg j k).1%4294967296 := by
      rw [data];simp only [payload,Use.col,col]
      (repeat' split) <;> first | omega | rfl
    have weight : X.readValue (.load j (.wt k)) = (s.arg j k).2 := by
      rw [data];simp only [payload,Use.col,wt]
      (repeat' split) <;> first | omega | rfl
    have valid : Pack.admissible (s.arg j k).1 := (args ⟨j,hj⟩).2 k
    have n := Fused.Plan.narrowID _ valid
    rw [n.1] at n
    unfold result
    rw [id,weight]
    dsimp only
    rw [Pack.cast _ valid]
    exact ⟨n.2,rfl⟩

theorem member (k : Nat) (hk : k < s.m) (j : Nat) (hj : j < s.n) :
    s.own j = k ↔ s.start k ≤ j ∧ j < s.upper k := by
  obtain ⟨b,a,c,_⟩ := h.place j hj
  constructor
  · rintro rfl;exact ⟨a,c⟩
  · rintro ⟨lo,hi⟩
    rcases Nat.eq_or_lt_of_le (h.locate hj hk hi) with e|lt
    · exact e
    have := h.next lt hk
    omega

-- Covers arbitrary misses interspersed with 0/1/2 hits. Only hit
-- positions consume phase generations. No extra generation per post.
theorem phases (k : Nat) (hk : k < s.m) (visits : List (Option Bool))
    (count : (visits.filterMap id).length = s.upper k - s.start k) :
    CommVerify.replay (Phase.tick 1584) visits (Phase.clean (s.start k)) =
      some (Phase.clean (s.upper k)) ∧
    (s.start k = s.upper k → ∀ j, j < s.n → s.own j ≠ k) := by
  have b := h.bounds k hk
  refine ⟨?_,?_⟩
  · rw [Phase.walk,count,Nat.add_sub_of_le b.1]
  · intro empty j hj eq
    have := (h.member k hk j hj).mp eq
    omega

theorem receivePhase (j : Nat) (hj : j < s.n) (early : Bool) :
    (s.row j).pre = (Phase.clean j).parity ∧ (s.row j).after = (Phase.clean (j+1)).parity ∧
    Phase.hit 1536 (List.finRange 1536) early (Phase.clean j) = some (Phase.clean (j+1)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,_⟩ := h.hit j hj
  exact ⟨a,b,Phase.success (List.nodup_finRange _) List.length_finRange early _⟩

#assert_proof_axioms received
#assert_proof_axioms phases
#assert_proof_axioms receivePhase
end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
