import SiteReader
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Image
variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}
  {a : Arena P} {m : Counters a X}

-- A decoder must cover all data reads in the NVL arenas, including
-- inactive queues (which have no hits). An instruction with multiple
-- words has one effect for each accessed word and participating lane.
structure Inventory (r : Reader a m) where
  ticket : U → Nat
  effect : Fin 16 → Fin 2 → Fin 8 → Nat → Nat → Nat → U
  project : ∀ j, j < 128 → ∀ u : Use,
    effect 15 0 0 j u.col.val u.lane.val = r.load j u ∧ ticket (r.load j u) = j
  classify : ∀ w, P.access w = .read → ∀ z : A, z.1 < 16 → z.2 < 101376 →
    P.address w = a.loc z →
    ∃ (owner : Fin 16) (ch : Fin 2) (src : Fin 8) (b l : Nat),
      ticket w < 128 ∧ selected b l ∧
      z = (owner.val,offset ch src (ticket w % 4) (4*b)) ∧
      w = effect owner ch src (ticket w) b l

namespace Inventory
variable {r : Reader a m} (d : Inventory r)
def real (j : Nat) (w : U) := d.ticket w = j ∧ P.access w = .read ∧
  ∃ c, P.address w = a.loc (data j c)

theorem iffUse (j : Nat) (h : j < 128) (w : U) :
    d.real j w ↔ ∃ u, w = r.load j u := by
  constructor
  · rintro ⟨eq,rd,c,hit⟩
    obtain ⟨o,x,y,b,l,_,mark,addr,code⟩ := d.classify w rd (data j c)
      (by change 15 < 16;decide) (by simp [data,offset];omega) hit
    obtain ⟨u,rfl,rfl⟩ := (footprint b l).mp mark
    obtain ⟨a1,a2,a3,_,_⟩ := isolate _ _ _ _ _ _ _ y.isLt (by omega) (by omega) addr.symm
    have oo : o = 15 := Fin.ext a1
    have xx : x = 0 := Fin.ext a2
    have yy : y = 0 := Fin.ext a3
    rw [oo,xx,yy,eq] at code
    exact ⟨u,code.trans (d.project j h u).1⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(d.project j h u).2,(r.hit j h u).1,_,(r.hit j h u).2⟩

structure Clock (r : Reader a m) where
  stamp : U → Nat
  mono : ∀ {u v}, X.cause u v → stamp u < stamp v
  pair : ∀ j, j < 128 → ∀ l, stamp (r.load j (.header l 0)) = stamp (r.load j (.header l 1))

-- No global clock ordering between lanes is assumed in Reader. Given
-- a linearization, a maximum exists even with simultaneous LDG effects.
theorem latest (ok : Consistent P X) (t : Clock r) (j : Nat) (h : j < 128) :
    ∃ l, let w := r.load j (last l 1)
         d.real j w ∧ (∀ u, d.real j u → t.stamp u ≤ t.stamp w) ∧
         X.cause w (a.write (pay (j/2))) ∧
         ∀ i, j < i → j%4 = i%4 → i < 128 → ∀ c, X.cause w (a.write (put i c)) := by
  let f := fun l => t.stamp (r.load j (last l 1))
  let times := (List.finRange 32).map f
  have mem (l : Fin 32) : f l ∈ times := List.mem_map.mpr ⟨l,by simp,rfl⟩
  cases he : times.max? with
  | none =>
    have inList := mem 0
    rw [List.max?_eq_none_iff.mp he] at inList
    contradiction
  | some tm =>
    obtain ⟨member,le⟩ := List.max?_eq_some_iff.mp he
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp member
    refine ⟨l,(d.iffUse j h _).mpr ⟨_,rfl⟩,?_,r.retire ok j h _ _ (by omega) (by omega),
      fun i lt eq hi => r.protect ok j i lt eq hi _⟩
    intro u hu
    obtain ⟨v,rfl⟩ := (d.iffUse j h u).mp hu
    have same : t.stamp (r.load j (last v.lane (part v))) = f v.lane := by
      unfold f last
      split
      · rfl
      · have hb : part v = 0 ∨ part v = 1 := by omega
        rcases hb with b|b <;> rw [b]
        exact t.pair j h _
    apply Nat.le_trans _ (le _ (mem v.lane))
    rw [← same]
    rcases r.frontier ok j h v with eq|pre
    · exact Nat.le_of_eq (congrArg t.stamp eq)
    · exact Nat.le_of_lt (t.mono pre)

#assert_proof_axioms latest
end Inventory
end Image
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
