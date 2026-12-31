import SiteReplay
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

-- One issued instruction in rank 15, channel 0, peer 0, or its
-- producer. CTA and rank select the queue before normalization.
-- The thread is the full CTA-local threadIdx.x, not just lane.
structure Span where
  op : Nat
  tid : Nat
  start : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def metaLD (l : Nat) : Span := ⟨1,480+l,1536,8⟩
def bulkLD : Span := ⟨2,480,0,1536⟩
def idLD (k : Nat) : Span := ⟨3,480+k,1544+4*k,4⟩
def wtLD (k : Nat) : Span := ⟨4,480+k,1560+4*k,4⟩
def bulkST : Span := ⟨5,224,0,1584⟩

def readsOf : List Span := (List.range 32).map metaLD ++ [bulkLD] ++
    (List.range 4).map idLD ++ (List.range 4).map wtLD

def issue : Use → Span
  | .x _ => bulkLD
  | .header l _ => metaLD l.val
  | .idx k => idLD k.val
  | .wt k => wtLD k.val

def wordIndex : Use → Nat
  | .x b => b.val
  | .header _ b => b.val
  | _ => 0

def eventWord (s : Span) (i : Nat) := s.start/4+i
def active (s : Span) (i : Nat) := 4*i+4 ≤ s.bytes

theorem forward (u : Use) :
    issue u ∈ readsOf ∧ active (issue u) (wordIndex u) ∧
    eventWord (issue u) (wordIndex u) = u.col.val ∧
    (issue u).tid%32 = u.lane.val ∧
    (issue u).start + 4*wordIndex u = 4*u.col.val := by
  have mem : issue u ∈ readsOf := by
    cases u <;> simp only [issue,readsOf,List.mem_append,List.mem_singleton,List.mem_map]
    · exact .inl (.inl (.inr trivial))
    · exact .inl (.inl (.inl ⟨_,List.mem_range.mpr (Fin.isLt _),rfl⟩))
    · exact .inl (.inr ⟨_,List.mem_range.mpr (Fin.isLt _),rfl⟩)
    · exact .inr ⟨_,List.mem_range.mpr (Fin.isLt _),rfl⟩
  refine ⟨mem,?_⟩
  cases u <;> simp [issue,wordIndex,eventWord,active,Use.col,Use.lane,metaLD,bulkLD,idLD,wtLD] <;> omega

theorem reverse {s : Span} {i : Nat} (record : s ∈ readsOf) (hi : active s i) :
    ∃ u : Use, s = issue u ∧ i = wordIndex u := by
  simp only [readsOf,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at record
  rcases record with ((⟨l,h,rfl⟩|rfl)|⟨k,h,rfl⟩)|⟨k,h,rfl⟩
  · simp only [active,metaLD] at hi
    exact ⟨.header ⟨l,h⟩ ⟨i,by omega⟩,rfl,rfl⟩
  · simp only [active,bulkLD] at hi
    exact ⟨.x ⟨i,by omega⟩,rfl,rfl⟩
  · simp only [active,idLD] at hi
    exact ⟨.idx ⟨k,h⟩,rfl,show i = 0 by omega⟩
  · simp only [active,wtLD] at hi
    exact ⟨.wt ⟨k,h⟩,rfl,show i = 0 by omega⟩

theorem unique {u v : Use} (eq : issue u = issue v) (ix : wordIndex u = wordIndex v) : u = v := by
  have val := (forward u).2.2.1
  have ln := (forward u).2.2.2.1
  rw [eq,ix,(forward v).2.2.1] at val
  rw [eq,(forward v).2.2.2.1] at ln
  apply (Example.recover u).symm.trans
  rw [← val,← ln,Example.recover]

theorem deposit {i : Nat} (hi : active bulkST i) : ∃ c : Col, i = c.val := by
  simp only [active,bulkST] at hi
  exact ⟨⟨i,by omega⟩,rfl⟩

theorem noPadding {s : Span} {i : Nat} (record : s ∈ readsOf) (hi : active s i) :
    eventWord s i < 394 := by
  obtain ⟨u,rfl,rfl⟩ := reverse record hi
  rw [(forward u).2.2.1]
  cases u <;> simp [Use.col] <;> omega

#assert_proof_axioms reverse
#assert_proof_axioms unique
#assert_proof_axioms noPadding
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
