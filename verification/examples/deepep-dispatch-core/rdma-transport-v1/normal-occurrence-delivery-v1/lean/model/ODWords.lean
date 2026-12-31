import ODPartition

/-! The integer representation of a 32-bit word is lossless on the
    entire legal domain. No floating-point operation is involved. -/
namespace Q1.OccurrenceDelivery

def weightWord (x : Nat) : BitVec 32 := BitVec.ofNat 32 x

theorem weightWord_exact {x : Nat} (small : x < 4294967296) :
    (weightWord x).toNat = x :=
  (BitVec.toNat_ofNat x 32).trans (Nat.mod_eq_of_lt small)

theorem weightWord_inj {x y : Nat} (a : x < 4294967296) (b : y < 4294967296) :
    weightWord x = weightWord y ↔ x = y := by
  refine ⟨fun e => ?_,fun e => congrArg weightWord e⟩
  exact (weightWord_exact a).symm.trans ((congrArg BitVec.toNat e).trans (weightWord_exact b))

theorem weightInt_inj (x y : BitVec 32) :
    (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by
  constructor
  · intro eq
    exact BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp eq)
  · rintro rfl
    rfl

variable {b : Batch} {l : Layout} {rows : List Row}

theorem Delivery.bounds (d : Delivery b l rows) (route : Routing b l) {w : Message}
    (mem : w ∈ validReceived rows) :
    w.localExpert < l.width w.dst ∧ w.localExpert < 2147483648 ∧
      w.weightBits < 4294967296 ∧ (weightWord w.weightBits).toNat = w.weightBits := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (d.tagged.mem_iff.mp hm)
  obtain ⟨width,bound,small⟩ := Partition.local_bounds route hx
  exact ⟨width,bound,small,weightWord_exact small⟩

/-- Replacing just the weight value by the integer interpretation of the
    unsigned word does not change the public receive list, even for zero. -/
theorem Delivery.rawWeights (d : Delivery b l rows) (route : Routing b l) :
    (validReceived rows).map (fun w => ((weightWord w.weightBits).toNat : Int)) =
      (validReceived rows).map (fun w => (w.weightBits : Int)) := by
  exact List.map_congr_left fun _ h => congrArg Int.ofNat (d.bounds route h).2.2.2

#print axioms weightWord_inj
#print axioms weightInt_inj
#print axioms Delivery.bounds
#print axioms Delivery.rawWeights
end Q1.OccurrenceDelivery
