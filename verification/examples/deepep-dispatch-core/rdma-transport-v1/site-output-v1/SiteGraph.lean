import SiteCell
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- One retained issue per batch. Transfers are split into word effects.
-- 'prior' is the state at entry, with zeroed control counters.
inductive E where
  | prior (a : A)
  | put (j : Nat) (c : Col)
  | read (j : Nat) (u : Use)
  | signal (batch : Nat)
  | observe (batch : Nat)
  | ack (batch : Nat)
  | poll (batch : Nat)
  | drain (j : Nat)
  | wait (j : Nat) (l : Fin 32)
  | joinAt (j : Nat)
  | imported (j : Nat)
  | issue (j : Nat)
  | tx (j : Nat)

def addr : E → A
  | .prior a => a
  | .put j c => data j c
  | .read j u => data j u.col
  | .signal _ | .observe _ => tailCell
  | .ack _ | .poll _ => head
  | _ => (0,0)

def access : E → Access
  | .prior _ => .write
  | .put j _ => if j < 128 then .write else .other
  | .read j _ => if j < 128 then .read else .other
  | .signal b | .ack b => if b < 64 then .write else .other
  | .observe b => if b < 64 then .read else .other
  | .poll b => if 2 ≤ b ∧ b < 64 then .read else .other
  | _ => .other

-- Local order retained by the projection. Asynchronous effects and
-- the cross-lane cuts are NOT ordered by a global timestamp here.
inductive PO : E → E → Prop where
  | reserve (j) : PO (.poll (j/2)) (.issue j)
  | metadata (j) (k : Fin 4) (b) :
      PO (.read j (.header ⟨k.val,by omega⟩ b)) (.read j (.idx k))
  | weight (j k) : PO (.read j (.idx k)) (.read j (.wt k))
  | finishPair (j k) : PO (.read j (.wt k)) (.wait j (Use.wt k).lane)
  | finishHeader (j l b) : PO (.read j (.header l b)) (.wait j l)
  | signals {b d} : b < d → PO (.signal b) (.signal d)
  | admission (b) : PO (.poll b) (.signal b)
  | releaseAt {b d} : b ≤ d → PO (.observe b) (.ack d)
  | publish (j) : PO (.drain j) (.signal (j/2))
  | doneAt {j d} : j/2 ≤ d → PO (.joinAt j) (.ack d)

def p (x : Body) : Program E A Nat where
  access := access
  address := addr
  writeValue
    | .put j c => word x j c
    | .signal b | .ack b => stop b
    | _ => 0
  programOrder := PO
  initializes
    | .prior _ => True
    | _ => False
  release
    | .signal _ => True
    | .ack b => b < 63
    | _ => False
  acquire
    | .observe _ | .poll _ => True
    | _ => False
  scopeCompatible _ _ := True

variable {x : Body}

theorem writes {w : E} (wr : (p x).access w = .write) :
    (∃ a, w = .prior a) ∨ (∃ j c, j < 128 ∧ w = .put j c) ∨
    (∃ k, k < 64 ∧ w = .signal k) ∨ ∃ k, k < 64 ∧ w = .ack k := by
  cases w <;> simp [p,access] at wr ⊢ <;> (try split at wr) <;> simp_all

def versions (x : Body) (c : Col) : Versions 128 4 (p x) where
  put j := .put j c
  typed q h := ⟨by simp [p,access,h],id⟩
  cover := by
    intro q _ w wr eq
    rcases writes wr with ⟨a,rfl⟩|⟨j,b,h,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · left; trivial
    · obtain ⟨s,rfl⟩ := (same _ _ _ _).mp eq
      exact .inr ⟨j,h,s,rfl⟩
    · exact False.elim ((controls q c).2 eq.symm)
    · exact False.elim ((controls q c).1 eq.symm)

theorem onlyReads {u : E} {j : Nat} {c : Col} (h : (p x).access u = .read)
    (a : (p x).address u = data j c) :
    ∃ i v, i < 128 ∧ i%4 = j%4 ∧ v.col = c ∧ u = .read i v := by
  cases u with
  | read i v =>
    obtain ⟨s,eq⟩ := (same _ _ _ _).mp a
    exact ⟨i,v,by simpa [p,access] using h,s,eq,rfl⟩
  | observe => exact False.elim ((controls j c).2 a.symm)
  | poll => exact False.elim ((controls j c).1 a.symm)
  | _ => simp [p,access] at h <;> split at h <;> contradiction

#assert_proof_axioms versions
#assert_proof_axioms onlyReads

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
