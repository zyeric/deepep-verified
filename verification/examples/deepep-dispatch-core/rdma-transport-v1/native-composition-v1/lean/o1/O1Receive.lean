import O1Cursor

/-! Reconstruct a *specific* acquire and its outstanding interval from
the endpoint. A load may sample an interior counter in this model. -/
namespace Q1.Progress.Output
open Extra.Fifo (Cross once)
variable {a : Input} {u : Run a} {d : D} {r : R} {i j k m n : Nat}

def pending (u : Run a) (d : D) (r : R) (n : Nat) :=
  ((u.state n).endp d r).copying

theorem tick (u : Run a) (d r n) :
    (u.state (n+1)).endp d r =
    ((u.state n).endp d r).tick a d r ((u.state n).tails d) ((u.site n).port (u.values n) d r) := by
  rw [u.next n]; rfl

private theorem noRead (x : Endpoint) (pub) (op : PortOp) (h : op ≠ .finishRead) :
    (x.tick a d r pub op).window.done = x.window.done := by
  cases op <;> simp [Endpoint.tick,Endpoint.go,Endpoint.write] at *
  all_goals split <;> simp [N9.Batching.push] <;> try split <;> rfl

private theorem finishSite {site : Site} {v : Values}
    (h : site.port v d r = .finishRead) : site = .finishRead d r := by
  cases site <;> simp [Site.port] at h
  all_goals (try split at h) <;> simp_all

theorem takenAt (x : Cross (taken u d r) i j) :
    u.site i = .finishRead d r ∧ pending u d r i = some (taken u d r (i+1)) ∧
    pending u d r (i+1) = none := by
  have op : (u.site i).port (u.values i) d r = .finishRead := by
    apply Classical.byContradiction
    intro ne
    have eq : taken u d r (i+1) = taken u d r i := by
      unfold taken
      rw [tick]
      exact noRead _ _ _ ne
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt x.1 x.2) eq.symm
  refine ⟨finishSite op,?_⟩
  have up := Nat.lt_of_le_of_lt x.1 x.2
  unfold pending taken at *
  rw [tick,op] at up ⊢
  cases e : ((u.state i).endp d r).copying with
  | none => simp [Endpoint.tick,e] at up
  | some h => simp only [Endpoint.tick,e,N9.Batching.pull]; split <;> simp

structure Start (u : Run a) (d : D) (r : R) (i m : Nat) : Prop where
  site : u.site i = .receive d r
  free : pending u d r i = none
  value : m = min (u.values i (.nvlTail d r) 0) (posted u d r i)
  saved : pending u d r (i+1) = some m
  before : taken u d r i < m
  fixed : taken u d r (i+1) = taken u d r i

private theorem request {x : Endpoint} {pub : S → Nat} {op : PortOp}
    (to : (x.tick a d r pub op).copying = some m) :
    (x.tick a d r pub op).window.done = x.window.done ∧
    (x.copying = some m ∨ ∃ t, op = .receive t ∧ x.copying = none ∧
      x.window.done < m ∧ m = min t x.window.tail) := by
  by_cases eq : op = .finishRead
  · subst op
    cases e : x.copying <;> simp [Endpoint.tick,e] at to
  refine ⟨noRead _ _ _ eq,?_⟩
  cases op with
  | receive t =>
    simp only [Endpoint.tick] at to
    split at to
    · rename_i h
      have := Option.some.inj to
      subst m
      exact .inr ⟨t,rfl,h.1,h.2,rfl⟩
    · exact .inl to
  | finishRead => contradiction
  | _ => left; simp only [Endpoint.tick] at to; try split at to
         all_goals exact to

private theorem receiveSite {site : Site} {v : Values} {t : Nat}
    (h : site.port v d r = .receive t) : site = .receive d r ∧ t = v (.nvlTail d r) 0 := by
  cases site <;> simp only [Site.port] at h <;> try contradiction
  all_goals split at h <;> simp_all

theorem earlierRequest (cold : u.state 0 = World.initial a) (active : pending u d r k = some m) :
    ∃ i, i < k ∧ Start u d r i m ∧
      ∀ j, i < j → j ≤ k → pending u d r j = some m ∧ taken u d r j = taken u d r i := by
  induction k with
  | zero => rw [pending,cold] at active; contradiction
  | succ k ih =>
    have h := active
    rw [pending,tick] at h
    obtain ⟨same,origin⟩ := request h
    have eq : taken u d r (k+1) = taken u d r k := by unfold taken; rw [tick]; exact same
    rcases origin with old|⟨t,op,free,lt,val⟩
    · obtain ⟨i,ik,p,kept⟩ := ih old
      refine ⟨i,by omega,p,?_⟩
      intro l il le
      by_cases last : l = k+1
      · subst l
        exact ⟨active,eq.trans (kept k ik (Nat.le_refl _)).2⟩
      exact kept l il (by omega)
    · obtain ⟨site,rfl⟩ := receiveSite op
      have bound : m = min (u.values k (.nvlTail d r) 0) (posted u d r k) := by
        rw [posted,Run.owner,← ((u.sound k).endp d r).equal]
        exact val
      refine ⟨k,Nat.lt_succ_self _,⟨site,free,bound,active,lt,eq⟩,?_⟩
      intro l kl le
      rw [show l = k+1 by omega]
      exact ⟨active,eq⟩

#assert_proof_axioms earlierRequest
#assert_proof_axioms takenAt
end Q1.Progress.Output
