import SiteQueue
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- An interleaving realizing the observed counters. Units are arbitrary.
-- The next batch may reserve before the previous one has been returned.
def delta : Use → Nat
  | .header _ _ => 52
  | .x _ => 55
  | .idx _ => 61
  | .wt _ => 62

def stamp : E → Nat
  | .prior _ => 0
  | .put j _ => 100*(j/2) + 10 + 10*(j%2)
  | .drain j => 100*(j/2) + 12 + 10*(j%2)
  | .signal b => 100*b + 30
  | .observe b => 100*b + 50
  | .issue j => 100*(j/2) + 5 + 10*(j%2)
  | .tx j => 100*(j/2) + 57 + 21*(j%2)
  | .imported j => 100*(j/2) + 51 + 21*(j%2)
  | .read j u => 100*(j/2) + delta u + 21*(j%2)
  | .wait j _ => 100*(j/2) + 65 + 21*(j%2)
  | .joinAt j => 100*(j/2) + 66 + 21*(j%2)
  | .ack b => 100*b + 115
  | .poll b => 100*b + 1

def fromEvent : E → E
  | .read j u => .put j u.col
  | .observe b => .signal b
  | .poll b => .ack (b-2)
  | z => z

def run (x : Body) : Execution E Nat where
  readsFrom := fromEvent
  readValue u := (p x).writeValue (fromEvent u)
  cause a b := stamp a < stamp b
  coherence a b := access a = .write ∧ access b = .write ∧ addr a = addr b ∧ stamp a < stamp b

theorem range (u : Use) : 52 ≤ delta u ∧ delta u ≤ 62 := by cases u <;> decide +revert

theorem reads {u : E} (h : access u = .read) :
    (∃ j v, j < 128 ∧ u = .read j v) ∨
    (∃ k, k < 64 ∧ u = .observe k) ∨ ∃ k, 2 ≤ k ∧ k < 64 ∧ u = .poll k := by
  cases u <;> simp [access] at h ⊢ <;> (try split at h) <;> simp_all

theorem valid {u : E} (rd : access u = .read) :
    access (fromEvent u) = .write ∧ addr (fromEvent u) = addr u ∧
    stamp (fromEvent u) < stamp u := by
  rcases reads rd with ⟨j,v,h,rfl⟩|⟨k,h,rfl⟩|⟨k,lo,h,rfl⟩
  · have := range v; simp [fromEvent,access,stamp,addr,h];omega
  · simp [fromEvent,access,stamp,addr,h]
  · simp [fromEvent,access,stamp,addr,show k-2 < 64 by omega];omega

theorem uniqueTime {u v : E} (wu : access u = .write) (wv : access v = .write)
    (eq : addr u = addr v) (t : stamp u = stamp v) : u = v := by
  rcases writes (x:=fun _ _ => 0) wu with ⟨a,rfl⟩|⟨j,c,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;>
    rcases writes (x:=fun _ _ => 0) wv with ⟨b,rfl⟩|⟨k,d,_,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩ <;>
    simp only [stamp] at t <;> try omega
  · exact congrArg E.prior eq
  · obtain ⟨_,rfl⟩ := (same _ _ _ _).mp eq
    congr 1;omega
  · congr 1;omega
  · congr 1;omega

theorem late {u z : E} (rd : access u = .read)
    (wr : access z = .write) (hit : addr (fromEvent u) = addr z)
    (newer : stamp (fromEvent u) < stamp z) : stamp u < stamp z := by
  rcases reads rd with ⟨j,v,h,rfl⟩|⟨k,h,rfl⟩|⟨k,lo,h,rfl⟩ <;>
    rcases writes (x:=fun _ _ => 0) wr with ⟨a,rfl⟩|⟨i,c,_,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩ <;>
    simp only [stamp,fromEvent] at newer ⊢ <;> try omega
  all_goals first
    | exact False.elim ((controls _ _).1 hit)
    | exact False.elim ((controls _ _).2 hit)
    | exact False.elim ((controls _ _).1 hit.symm)
    | exact False.elim ((controls _ _).2 hit.symm)
    | simp [addr,head,tailCell,fromEvent] at hit; done
    | have slot := ((same _ _ _ _).mp hit).1; have := range v; omega

#assert_proof_axioms late

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
