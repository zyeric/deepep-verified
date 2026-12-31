import ActiveConsistent
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Sink
open Four
variable {rs : List Row} (h : aligned rs) (e : A → Nat)

def expected (z : Row) : Key → Nat
  | .x w => xword z w.val
  | .id k => Pack.localize 30 2 (src (producer z) z.q k).1
  | .wt k =>
    let field := src (producer z) z.q k
    Pack.filterWeight (Pack.localize 30 2 field.1) field.2

def lane : Key → Fin 32
  | .x _ => 0
  | .id k | .wt k => ⟨k.val,by omega⟩

theorem present (k : Key) :
    site k ∈ actual.outputs ∧ part k < unitCount (site k) ∧ (site k).tid = 480+(lane k).val := by
  rw [template.2.2]
  cases k with
  | x w => exact ⟨by simp [site],by simp [part,unitCount,site,outX],rfl⟩
  | id k => exact ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩)))),by decide +revert,rfl⟩
  | wt k => exact ⟨List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩)),by decide +revert,rfl⟩

include h in
theorem resultBits (i : Ticket rs) (k : Key) : result e i k = expected rs[i] k := by
  have pair (l : Fin 4) :
      let z := rs[i]
      let a := src (producer z) z.q l
      transform ((exec (body rs) e).readValue ((Four.view (body rs) e).load i (.idx l)))
        ((exec (body rs) e).readValue ((Four.view (body rs) e).load i (.wt l))) =
        (Pack.localize 30 2 a.1,Pack.filterWeight (Pack.localize 30 2 a.1) a.2) := by
    let z := rs[i]
    have qlt : z.q < 64 := (position h i i.isLt).2.2.1
    have a := activeID h e i i.isLt l
    have cast := Pack.cast _ (Payload.signed (producer z) ⟨z.q,qlt⟩ l)
    have agree {id id' w w' : Nat} (ids : id = id') (ws : w = w') :
        (Pack.localize 30 2 id,Pack.filterWeight (Pack.localize 30 2 id) w) =
        (Pack.localize 30 2 id',Pack.filterWeight (Pack.localize 30 2 id') w') := by rw [ids,ws]
    exact agree ((congrArg Pack.widen a.1).trans cast) a.2.2
  cases k with
  | x w => exact (activeX h e i i.isLt w).2.1
  | id l => exact congrArg Prod.fst (pair l)
  | wt l => exact congrArg Prod.snd (pair l)

def Joined (rs : List Row) (slots : List Nat) :=
  let init := Four.retained slots
  let p := program init rs
  let x := run init rs
  Integrated rs slots ∧ Consistent p x ∧ x.cause .finish .start ∧
  (∀ i : Ticket rs, ∀ k,
    let w := Event.store i k
    let r := Event.consume i k
    site k ∈ actual.outputs ∧ p.address w = .inr (rs[i].target,k) ∧
    (∀ z, p.access z = .write → p.address z = p.address r → z = w) ∧
    Exact p x r w ∧ x.readValue r = expected rs[i] k ∧
    x.cause w (.ring (.wait i (lane k))) ∧ x.cause w .finish ∧ x.cause .start r) ∧
  (∀ i : Ticket rs, ∀ k,
    x.cause (.ring (.read i (.wt k))) (.store i (.id k)) ∧
    p.programOrder (.store i (.id k)) (.store i (.wt k)) ∧
    x.cause (.store i (.id k)) (.store i (.wt k))) ∧
  (∀ j : Ticket rs, ∀ u, (Four.view (body rs) init).listed j u →
    ∃ v : Use, u = .read j v ∧ Exact p x (.ring u) (.ring (.put j v.col)) ∧
    ∀ t, j.val < t → j.val%4 = t%4 → t < rs.length →
      x.readsFrom (.ring (.poll (creditPoll t))) = .ring (.ack (headAt t/2-1)) ∧
      x.cause (.ring u) (.ring (.ack (headAt t/2-1))) ∧
      ∀ c, x.cause (.ring u) (.ring (.put t c)))

theorem join {slots : List Nat} (a : Integrated rs slots) : Joined rs slots := by
  have hh := a.2.1
  let init := Four.retained slots
  refine ⟨a,consistent hh init,show 70000 < 70001 by decide,?_,?_,?_⟩
  · intro i k
    refine ⟨(present k).1,rfl,?_,⟨rfl,rfl⟩,resultBits hh init i k,?_,?_,by exact (by decide : 70001 < 70002)⟩
    · intro z wr eq
      cases z <;> try contradiction
      rename_i j l
      change Sum.inr (α:=A) (rowOf j,l) = .inr (rowOf i,k) at eq
      obtain ⟨id,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
      rw [once hh id]
    · change 10*first i+writeAt k < 10*(first i+7);have := rangeAt k;omega
    · change 10*first i+writeAt k < 70000;have := early hh i;have := rangeAt k;omega
  · intro i k
    refine ⟨?_,⟨rfl,k,rfl,rfl⟩,?_⟩
    · change 10*(first i+6) < 10*first i+62;omega
    · change 10*first i+62 < 10*first i+66;omega
  · intro j u hit
    obtain ⟨v,rfl⟩ := ((Four.view (body rs) init).iffLoad _ _).mp hit
    have ord := Four.order (body rs) init
    have ok' := ok (body rs) init
    have size := hh.1
    have rd := ord.current ok' j (by omega) v
    refine ⟨v,Four.load _ _ _ _,⟨congrArg Event.ring rd.1,rd.2⟩,?_⟩
    intro t lt eq ht
    have m := ord.mapped ok' hh (observed _ _ hh) _ t lt eq ht _ hit
    exact ⟨congrArg Event.ring m.1,Nat.mul_lt_mul_of_pos_left m.2.2.1 (by decide),
      fun c => Nat.mul_lt_mul_of_pos_left (m.2.2.2.1 c) (by decide)⟩

theorem measured : Joined runA entryA ∧ Joined runB entryB :=
  ⟨join captured.1,join captured.2⟩

#assert_proof_axioms measured
end Sink
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
