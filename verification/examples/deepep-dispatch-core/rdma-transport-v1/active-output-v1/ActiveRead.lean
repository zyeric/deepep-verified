import ActiveData
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}
  {a : Arena P} {Q : Queue 128 P X}

-- The raw record at (j,s) is a vector. Project word i before asking
-- which modeled use, if any, corresponds to this word.
structure Decode (a : Arena P) where
  effect : Nat → Span → Nat → U
  hit : ∀ j, j < 128 → ∀ s ∈ actual.reads, ∀ i, active s i →
    let u := effect j s i
    P.access u = .read ∧ P.address u = a.loc (15,1584*(j%4)+s.start+4*i)
  issued : ∀ j, j < 128 → ∀ c : Col, effect j bulkST c.val = a.write (put j c)

namespace Decode
variable (d : Decode a)

def listed (j : Nat) (u : U) :=
  ∃ s ∈ actual.reads, ∃ i, active s i ∧ u = d.effect j s i

def load (j : Nat) (v : Use) := d.effect j (issue v) (wordIndex v)

theorem iffLoad (j : Nat) (u : U) :
    d.listed j u ↔ ∃ v, u = d.load j v := by
  constructor
  · rintro ⟨s,h,i,live,rfl⟩
    rw [template.1] at h
    obtain ⟨v,rfl,rfl⟩ := reverse h live
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,template.1.symm ▸ (forward v).1,_,(forward v).2.1,rfl⟩

theorem typed (j : Nat) (hj : j < 128) (v : Use) :
    P.access (d.load j v) = .read ∧ P.address (d.load j v) = a.loc (data j v.col) := by
  have st := forward v
  obtain ⟨rd,addr⟩ := d.hit j hj _ (template.1.symm ▸ st.1) _ st.2.1
  unfold load
  refine ⟨rd,addr.trans ?_⟩
  simp only [data,offset]
  congr 2
  have eq := st.2.2.2.2
  omega

-- If a target execution has reads of this ring other than captured
-- effects, completeness fails. The proof below also works without
-- completeness, in which case it covers only the log.
def Complete := ∀ u, P.access u = .read → ∀ j c, P.address u = a.loc (data j c) →
  ∃ t, t < 128 ∧ d.listed t u

theorem back (all : d.Complete) (u : U) (rd : P.access u = .read) (j : Nat) (c : Col)
    (addr : P.address u = a.loc (data j c)) :
    ∃ t, ∃ v : Use, t < 128 ∧ t%4 = j%4 ∧ v.col = c ∧ u = d.load t v := by
  obtain ⟨t,ht,h⟩ := all u rd j c addr
  obtain ⟨v,rfl⟩ := (d.iffLoad t u).mp h
  have eq := a.separate _ _ (Image.bounded (put t v.col)).1 (Image.bounded (put j c)).1
    (Image.bounded (put t v.col)).2 (Image.bounded (put j c)).2 ((d.typed _ ht v).2.symm.trans addr)
  obtain ⟨slot,col⟩ := (same t j v.col c).mp eq
  exact ⟨t,v,ht,slot,col,rfl⟩

#assert_proof_axioms back
end Decode
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
