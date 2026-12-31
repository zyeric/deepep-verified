import SiteGraph
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

variable {x : Body} {e : Execution E Nat}

-- Read values are the observed counters, never reads-from identifiers.
structure Samples (e : Execution E Nat) : Prop where
  tail : ∀ j (h : j < snap.length), e.readValue (.observe (j/2)) = snap[j].tail
  head : ∀ j, 4 ≤ j → ∀ h : j < snap.length, e.readValue (.poll (j/2)) = snap[j].head

def sites (x : Body) (obs : Samples e) : Trace.Sites (p x) e snap where
  tail := tailCell
  signal := E.signal
  published := by
    intro w wr eq
    rcases writes wr with ⟨a,rfl⟩|⟨j,b,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · exact .inl rfl
    · exact False.elim ((controls j b).2 eq)
    · exact .inr ⟨i,rfl,rfl,trivial⟩
    · simp [p,addr,head,tailCell] at eq
  ordered _ _ lt _ := .signals lt
  observe j := .observe (j/2)
  observed j h := ⟨by simp [p,access,show j/2 < 64 by rw [amount] at h;omega],
    rfl,trivial,obs.tail j h⟩
  compatible := by intros; trivial
  head := head
  ack h := .ack (h/2-1)
  refunds := by
    intro w wr eq
    rcases writes wr with ⟨a,rfl⟩|⟨j,b,_,rfl⟩|⟨i,_,rfl⟩|⟨i,hi,rfl⟩
    · exact .inl rfl
    · exact False.elim ((controls j b).1 eq)
    · simp [p,addr,head,tailCell] at eq
    · exact .inr ⟨stop i,congrArg E.ack (by unfold stop;omega),rfl,
        by rw [amount];unfold refund stop;omega⟩
  mid h paid lt := by
    change h/2-1 < 63
    rw [amount] at lt; unfold refund at paid; omega
  submit j h lt paid := by
    apply PO.releaseAt
    unfold refund at paid; omega
  poll j := .poll (j/2)
  sampled j lo h := ⟨by simp [p,access,show 2 ≤ j/2 by omega,show j/2 < 64 by rw [amount] at h;omega],
    rfl,trivial,obs.head j lo h,.admission _⟩
  scopes := by intros;trivial

-- Extra edges needed at precisely the device boundaries.
structure Edges (e : Execution E Nat) : Prop where
  -- completion before export, and credit before the next TMA deposit
  flush : ∀ j, j < 128 → ∀ c, e.cause (.put j c) (.drain j)
  reserve : ∀ j, 4 ≤ j → j < 128 → ∀ c, e.cause (.poll (j/2)) (.put j c)
  -- arrival in the reader's proxy and delivery to participating lanes
  see : ∀ j, j < 128 → e.cause (.observe (j/2)) (.imported j)
  start : ∀ j, j < 128 → ∀ u, e.cause (.imported j) (.read j u)
  -- completion through mbarrier for X, through program order for scalars
  finish : ∀ j, j < 128 → ∀ u, e.cause (.read j u) (.wait j u.lane)
  -- completion of the PTX warp barrier to the head owner
  cross : ∀ j, j < 128 → ∀ l, e.cause (.wait j l) (.joinAt j)

variable (ok : Consistent (p x) e) (obs : Samples e) (hw : Edges e)
include ok obs

theorem forward (j : Nat) (h : j < 128) :
    e.readsFrom (.observe (j/2)) = .signal (j/2) ∧
    e.cause (.signal (j/2)) (.observe (j/2)) := by
  have a := tailSource groups (sites x obs) ok j (by rwa [amount])
  exact ⟨a.1,a.2.2⟩

theorem refundAt (j : Nat) (lo : 4 ≤ j) (h : j < 128) :
    e.readsFrom (.poll (j/2)) = .ack (j/2-2) ∧ (p x).release (.ack (j/2-2)) ∧
    e.cause (.ack (j/2-2)) (.poll (j/2)) := by
  have a := headSource groups (sites x obs) ok j lo (by rwa [amount])
  have eq : (sites x obs).ack (creditAt j) = .ack (j/2-2) :=
    congrArg E.ack (show creditAt j/2-1 = j/2-2 by unfold creditAt; omega)
  rw [eq] at a
  exact a

include hw
theorem ready (j : Nat) (h : j < 128) (c : Col) :
    e.cause (.put j c) (.observe (j/2)) :=
  ok.causeTrans (hw.flush j h c)
    (ok.causeTrans (ok.programOrderCausal (.publish j)) (forward ok obs j h).2)

theorem replacement (j : Nat) (lo : 4 ≤ j) (hj : j < 128) (c : Col) :
    e.cause (.ack (j/2-2)) (.put j c) :=
  ok.causeTrans (refundAt ok obs j lo hj).2.2 (hw.reserve j lo hj c)

omit obs in
theorem retired (i : Nat) (hi : i < 128) (u : Use) {d : Nat} (lt : i/2 ≤ d) :
    e.cause (.read i u) (.ack d) :=
  ok.causeTrans (hw.finish i hi u)
    (ok.causeTrans (hw.cross i hi u.lane) (ok.programOrderCausal (.doneAt lt)))

theorem current (j : Nat) (hj : j < 128) (u : Use) :
    Exact (p x) e (.read j u) (.put j u.col) := by
  have visible := ok.causeTrans (ready ok obs hw j hj u.col)
    (ok.causeTrans (hw.see j hj) (hw.start j hj u))
  have rd : (p x).access (.read j u) = .read := by simp [p,access,hj]
  have rf := ok.readsFromUnique rd visible ((versions x u.col).classify ok j hj rfl
    (fun i lt same => ok.causeTrans (ready ok obs hw i (by omega) u.col)
      (ok.causeTrans (ok.programOrderCausal (.releaseAt (d:=j/2-2) (by omega)))
        (replacement ok obs hw j (by omega) hj u.col)))
    (fun i lt same hi => ok.causeTrans (retired ok hw j hj u (d:=i/2-2) (by omega))
      (replacement ok obs hw i (by omega) hi u.col)))
  exact ⟨rf,(ok.valueAgreement rd).trans (congrArg (p x).writeValue rf)⟩

#assert_proof_axioms current
#assert_proof_axioms refundAt

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
