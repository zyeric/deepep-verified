import DispatchSite
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- Masks at a530, b340, b3b0 and bcc0 respectively. Lane 0 is
-- the only participant in the remaining-count test at bcc0.
def gate (r : Slice) (l : Lane) : Cmd → Prop
  | .header => True
  | .putMeta | .takeX | .putX => r.p4.testBit l.val = false
  | .index | .weight | .putId | .putWt => r.ge.testBit l.val = false
  | .credit => r.p3.testBit l.val = true ∧ r.p4.testBit l.val = false ∧ r.nz = 1
  | .last => r.p3.testBit l.val = true ∧ r.p4.testBit l.val = false ∧ r.nz = 0

def branch (j : J) (l : Lane) : Cmd → Prop
  | .header => True
  | .putMeta | .takeX | .putX => l.val = 0
  | .index | .weight | .putId | .putWt => l.val < 4
  | .credit => l.val = 0 ∧ j.val+1 = limit j ∧ j.val ≠ 127
  | .last => l.val = 0 ∧ j.val+1 = limit j ∧ j.val = 127

theorem masks : ∀ l : Lane, full.testBit l.val = true ∧
    ((full-1).testBit l.val = false ↔ l.val = 0) ∧
    ((full-15).testBit l.val = false ↔ l.val < 4) := by decide +kernel

theorem gates (b : Frame) (j : J) (l : Lane) (c : Cmd) :
    gate (expectedAt b j) l c ↔ branch j l c := by
  obtain ⟨f,g,t⟩ := masks l
  have a := (bounds j).2.2.2.1
  cases c <;> simp [gate,branch,expectedAt,g,t]
  all_goals
    simp only [a]
    by_cases h : j.val+1 = limit j
    · simp [h,f] <;> omega
    · simp [h]

def expanded (m : Burst) (c : Cmd) (l : Lane) : Inst :=
  ⟨c.pc,l,m.ticket,c.base,m.start+m.stride*l.val,m.width⟩

-- The unlogged instruction is inserted only at the predicated metadata
-- site. Other data and credit instructions must come from a real packet.
def occurs (r : Slice) (j : J) (l : Lane) (c : Cmd) (u : Inst) :=
  (c = .putMeta ∧ r.p4.testBit l.val = false ∧
    u = ⟨0xb3c0,l,j,.outMeta,8*r.row,8⟩) ∨
  ∃ m ∈ r.log, m.code = tag+c.id ∧ l.val < m.lanes ∧ u = expanded m c l

theorem idUnique (a b : Cmd) (h : a.id = b.id) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

def listed (i : Nat) := [Cmd.header,.takeX,.putX,.index,.weight,.putId,.putWt] ++
  if test3 i then [if 128-(i+1)=0 then Cmd.last else Cmd.credit] else []

theorem listedIff (j : J) (c : Cmd) (l : Lane) :
    (c ∈ listed j ∧ l.val < c.count) ↔ c ≠ .putMeta ∧ branch j l c := by
  have a := (bounds j).2.2.2.1
  have last := (bounds j).2.2.2.2
  have a32 := l.isLt
  by_cases e : test3 j
  · have stop := a.mp e
    by_cases q : 128-(j.val+1)=0
    · have done := last.mp q
      cases c <;> simp only [listed,ite_eq_left e,branch,Cmd.count] <;>
        simp only [q,↓reduceIte] <;> simp <;> omega
    · have more := mt last.mpr q
      cases c <;> simp only [listed,ite_eq_left e,branch,Cmd.count] <;>
        simp only [q,↓reduceIte] <;> simp <;> omega
  · have cont := mt a.mpr e
    cases c <;> simp [listed,e,branch,Cmd.count] <;> omega

theorem coversSite (b : Frame) (j : J) (l : Lane) (c : Cmd) (u : Inst) :
    occurs (expectedAt b j) j l c u ↔ branch j l c ∧ u = instanceAt j (dst b j) c l := by
  constructor
  · rintro (⟨rfl,g,rfl⟩|⟨m,p,eq,lt,rfl⟩)
    · exact ⟨(gates b j l .putMeta).mp g,by simp [expectedAt,instanceAt,Cmd.pc,Cmd.start,
        Cmd.step,Cmd.width,Cmd.base]⟩
    change m ∈ (listed j).map (burst j (dst b j)) at p
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp p
    have e : a = c := idUnique a c (Nat.add_left_cancel eq)
    subst a
    exact ⟨((listedIff j c l).mp ⟨ha,lt⟩).2,rfl⟩
  · rintro ⟨g,rfl⟩
    by_cases h : c = .putMeta
    · subst c
      exact .inl ⟨rfl,(gates b j l .putMeta).mpr g,by simp [expectedAt,instanceAt,
        Cmd.pc,Cmd.start,Cmd.step,Cmd.width,Cmd.base]⟩
    obtain ⟨member,lt⟩ := (listedIff j c l).mpr ⟨h,g⟩
    exact .inr ⟨burst j (dst b j) c,List.mem_map.mpr ⟨c,member,rfl⟩,rfl,lt,rfl⟩

theorem reverseLog (b : Frame) (j : J) {m : Burst} (p : m ∈ (expectedAt b j).log)
    {i : Nat} (li : i < m.lanes) :
    ∃ c l, c ≠ Cmd.putMeta ∧ l.val = i ∧ m.code = tag+c.id ∧
       gate (expectedAt b j) l c ∧ expanded m c l = instanceAt j (dst b j) c l := by
  change m ∈ (listed j).map (burst j (dst b j)) at p
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp p
  have bound : a.count ≤ 32 := by cases a <;> decide
  let l : Lane := ⟨i,Nat.lt_of_lt_of_le li bound⟩
  have h := (listedIff j a l).mp ⟨ha,li⟩
  exact ⟨a,l,h.1,rfl,rfl,(gates b j l a).mpr h.2,rfl⟩

#assert_proof_axioms coversSite
#assert_proof_axioms reverseLog
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch
