import CacheRows

namespace N9.Handoff.Cache
open JointReceiver

def combine (cached : Bool) (rank : Nat) (w : Split) (channels : Fin 2 → Channel) :=
  stores cached rank w 0 (channels 0) ++ stores cached rank w 1 (channels 1)

variable {cached : Bool} {src : Source} {w : Split} {a : Fin 2 → Channel}

theorem unique (ok : ∀ c, Input cached src (w c) (a c)) (rank : Nat) :
    ((combine cached rank w a).map Prod.fst).Nodup := by
  have one (c : Fin 2) : (((log w c (a c)).entries.map Prod.snd).map (embed w c)).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun bad eq => bad (injective w c eq)) (logSound (ok c)).1.unique
  rw [combine,List.map_append,keys,keys,List.nodup_append]
  refine ⟨one 0,one 1,?_⟩
  intro i mi j mj
  obtain ⟨localI,mleft,rfl⟩ := List.mem_map.mp mi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mj
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mleft
  have pos := (logSound (ok 0)).1.placed e me
  exact disjoint w (List.getElem?_eq_some_iff.mp pos).choose

theorem stored (ok : ∀ c, Input cached src (w c) (a c)) (rank pos : Nat) (row : Row) :
    (pos,row) ∈ combine cached rank w a ↔
    ∃ img, (flat w)[pos]? = some img ∧ row = spec cached src rank img := by
  have up (c : Fin 2) (h : (pos,row) ∈ stores cached rank w c (a c)) :
      ∃ img, (flat w)[pos]? = some img ∧ row = spec cached src rank img := by
    obtain ⟨i,img,atI,rfl,rfl⟩ := (membership (ok c) rank pos row).mp h
    exact ⟨img,(atEmbed w c (List.getElem?_eq_some_iff.mp atI).choose).trans atI,rfl⟩
  rw [combine,List.mem_append]
  constructor
  · exact fun h => h.elim (up 0) (up 1)
  rintro ⟨img,atI,rfl⟩
  obtain ⟨c,j,inside,rfl⟩ := onto w pos (List.getElem?_eq_some_iff.mp atI).choose
  have member := (membership (ok c) rank (embed w c j) (spec cached src rank img)).mpr
    ⟨j,img,(atEmbed w c inside).symm.trans atI,rfl,rfl⟩
  rcases source_cases c with rfl | rfl
  · exact .inl member
  · exact .inr member

theorem lookup (ok : ∀ c, Input cached src (w c) (a c)) (rank pos : Nat) :
    (combine cached rank w a).reverse.lookup pos =
      (flat w)[pos]?.map (spec cached src rank) := by
  have eq (row : Row) := (Queue.readback (ops:=combine cached rank w a)
    (out:=fun i => (combine cached rank w a).reverse.lookup i) (fun _ => rfl)
    (unique ok rank) pos row).trans (stored ok rank pos row)
  cases found : (flat w)[pos]? with
  | some img => exact (eq _).mpr ⟨img,found,rfl⟩
  | none =>
    cases seen : (combine cached rank w a).reverse.lookup pos with
    | none => rfl
    | some row =>
      obtain ⟨_,bad,_⟩ := (eq row).mp seen
      simp [found] at bad

-- Reusing the rank/channel prefixes is valid when the per-source routes
-- are unchanged. Payload, scaling and cross-source merge can all change.
theorem reuse {first next : Source} {later : Fin 2 → Channel}
    (build : ∀ c, Input false first (w c) (a c))
    (replay : ∀ c, Input true next (w c) (later c)) (rank pos : Nat) :
    ((combine false rank w a).reverse.lookup pos).isSome =
      ((combine true rank w later).reverse.lookup pos).isSome ∧
    ∀ img, (flat w)[pos]? = some img →
      ∃ v, (combine true rank w later).reverse.lookup pos = some v ∧
        ∀ i : Fin 536, i.val < 528 → v.base i = (next.payload img.source img.token i.val).val := by
  rw [lookup build,lookup replay]
  refine ⟨by simp,?_⟩
  intro img found
  rw [found]
  exact ⟨_,rfl,payload true next rank img⟩

#assert_proof_axioms reuse
#assert_proof_axioms unique
end N9.Handoff.Cache
