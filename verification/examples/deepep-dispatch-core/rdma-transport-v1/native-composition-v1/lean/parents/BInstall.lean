import BProtection

/-! Recover an actual packing, lock acquisition and release, from
finite bitmap membership. This includes holes above the ready prefix. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z b e f N : Nat}

structure Installation (u : Run a) (d : D) (s : S) (q t p l f : Nat) : Prop where
  token : t ∈ a.tokens d s
  identity : a.ticket d s t = q
  order : p < l ∧ l < f
  pack : CreditBridge.Pack u s t p
  acquired : u.site l = .mark s t d ∧ (((u.state l).tx s).lane d).held = none
  held : ∀ b, l < b → b ≤ f → CreditBridge.Hold u d s b q
  release : u.site f = .mark s t d
  marked : CreditBridge.Installed u d s f q
  stable : ∀ b, p < b → b ≤ f → cache u d s t b = cache u d s t (p+1)
  quiet : ∀ b, p < b → b ≤ f → ¬ CreditBridge.Request u d s (Input.warp t) b
  wrapped : 4 ≤ q → ∃ j i h v m, Receipt u d s t p j i h v m

theorem installation (cold : u.state 0 = World.initial a)
    (safe : CreditBridge.HistorySafe u N) (lt : f < N)
    (mark : CreditBridge.Mark u d s f q) :
    ∃ t p l, Installation u d s q t p l f := by
  have record := safe.marking f lt d s q mark
  obtain ⟨t,l,p,pl,lf,hit,idx,pack,_,act,openLock,keep,release,retained,_⟩ := record.joined
  refine ⟨t,p,l,hit,idx,⟨pl,lf⟩,pack,⟨act,openLock⟩,keep,release,record,retained,?_,?_⟩
  · intro b pb bf
    refine CreditBridge.silence u d s hit (CreditBridge.packedMono u s pb pack.2) ?_
    rw [idx]
    exact fun covered => mark.1 (CreditBridge.coveredMono u d s bf covered)
  · intro wrapped
    exact receipt cold safe (by omega) pack hit (idx.symm ▸ wrapped)

theorem installed (cold : u.state 0 = World.initial a)
    (safe : CreditBridge.HistorySafe u N) (on : CreditBridge.covered (u.state N) d s q) :
    ∃ t p l f, f < N ∧ Installation u d s q t p l f := by
  obtain ⟨f,lt,mark⟩ := markOf cold on
  obtain ⟨t,p,l,history⟩ := installation cold safe lt mark
  exact ⟨t,p,l,f,lt,history⟩

theorem Installation.unique (x : Installation u d s q t p l f) {t' p' l' f' : Nat}
    (y : Installation u d s q t' p' l' f') : t = t' ∧ p = p' ∧ l = l' ∧ f = f' := by
  have same := ticketUnique x.token y.token (x.identity.trans y.identity.symm)
  have mark := markUnique x.marked.fresh y.marked.fresh
  subst t' f'
  have lt := x.order.2
  have lt' := y.order.2
  refine ⟨rfl,packUnique x.pack y.pack,?_,rfl⟩
  rcases Nat.lt_trichotomy l l' with less|eq|more
  · have h := x.held l' less (Nat.le_of_lt lt')
    cases y.acquired.2.symm.trans h
  · exact eq
  · have h := y.held l more (Nat.le_of_lt lt)
    cases x.acquired.2.symm.trans h

theorem ready (cold : u.state 0 = World.initial a)
    (safe : CreditBridge.HistorySafe u N) (member : q < (u.state N).ready d s) :
    ∃ t p l f, f < N ∧ Installation u d s q t p l f :=
  installed cold safe ((safe.here.bitmap d s q).mp member q (Nat.le_refl _))

theorem ticket (cold : u.state 0 = World.initial a) (safe : CreditBridge.HistorySafe u N)
    (done : Complete a (u.cut N)) (inRange : q < a.total d s) :
    ∃ t p l f, f < N ∧ Installation u d s q t p l f := by
  have eq : (u.state N).ready d s = a.total d s := (done.links d s).1
  exact ready cold safe (eq.symm ▸ inRange)

#assert_proof_axioms installation
#assert_proof_axioms installed
#assert_proof_axioms Installation.unique
#assert_proof_axioms ready
#assert_proof_axioms ticket
end Q1.Progress.Native.Joint
