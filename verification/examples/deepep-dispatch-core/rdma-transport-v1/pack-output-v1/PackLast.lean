import PackClose

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer}

namespace Pack
variable {x : Origins p L false} {f : Frame x r} {h : Flow f}

namespace Ordinary
variable (o : Ordinary h) {a : Sender x}

def usesAt (j : Nat) : List E :=
  (List.finRange 1536).map (fun b => h.service b j) ++
  (List.finRange 32).flatMap (fun l => (List.finRange 4).map (f.load l j)) ++
  (List.finRange 32).flatMap (fun l => (List.finRange 4).map (o.masks.read l j)) ++
  (List.finRange 4).flatMap (fun k =>
    (List.finRange 4).map (o.load j k false) ++ (List.finRange 4).map (o.load j k true))

theorem membership (j : Nat) (u : E) : u ∈ o.usesAt j ↔ o.Use j u := by
  simp only [usesAt,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro (((⟨b,rfl⟩ | ⟨l,b,rfl⟩) | ⟨l,b,rfl⟩) | ⟨k,⟨b,rfl⟩|⟨b,rfl⟩⟩)
    · exact .xByte b
    · exact .rank l b
    · exact .maskByte l b
    · exact .field k false b
    · exact .field k true b
  · intro member
    cases member with
    | xByte b => exact .inl (.inl (.inl ⟨b,rfl⟩))
    | rank l b => exact .inl (.inl (.inr ⟨l,b,rfl⟩))
    | maskByte l b => exact .inl (.inr ⟨l,b,rfl⟩)
    | field k w b =>
      right
      cases w
      · exact ⟨k,.inl ⟨b,rfl⟩⟩
      · exact ⟨k,.inr ⟨b,rfl⟩⟩

-- A logical cut, not a hardware clock or a claim of a unique last lane.
theorem last (proof : o.Complete a) (j : Nat) (hj : j < (L.jobs r).length) :
    ∃ u, o.Use j u ∧ (∀ v, o.Use j v → f.a.stamp v ≤ f.a.stamp u) ∧
      Safe f j u ∧ ∀ i, j < i → j%4 = i%4 → i < (L.jobs r).length →
        ∀ b, f.a.stamp u < f.a.stamp ((f.wire b).slot.put i) := by
  let times := (o.usesAt j).map f.a.stamp
  have one : f.a.stamp (h.service 0 j) ∈ times :=
    List.mem_map.mpr ⟨_,(o.membership _ _).mpr (.xByte 0),rfl⟩
  cases he : times.max? with
  | none =>
    rw [List.max?_eq_none_iff.mp he] at one
    contradiction
  | some t =>
    obtain ⟨mem,le⟩ := List.max?_eq_some_iff.mp he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    have use := (o.membership _ _).mp hu
    have done := proof.retired j hj u use
    exact ⟨u,use,fun v hv => le _ (List.mem_map.mpr ⟨v,(o.membership _ _).mpr hv,rfl⟩),
      done,fun i lt same hi b => f.a.mono (done.2 i lt same hi b)⟩

#assert_proof_axioms last
end Ordinary
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
