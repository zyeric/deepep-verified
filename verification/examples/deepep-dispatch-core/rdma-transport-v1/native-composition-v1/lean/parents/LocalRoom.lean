import InFlight

namespace InFlight
open ForwardCredit CommVerify CommVerify.Readers
variable {n : Nat} {g : Spec n} {s t : State n} {xs : List (Frame n)}
    {x : History.Issue n} {i : Nat} {w : Warp}

theorem large {cfg : History.Config n} (sent : History.Certified cfg x) :
    x.pre.head + cfg.chunk ≤ x.post.head := by
  generalize hp : x.pre = p
  generalize hq : x.post = q
  have act := sent.update
  have better := sent.advances
  rw [hp,hq] at act better
  simp only [Credit.coordinate] at act
  repeat first | split at act | contradiction
  all_goals try contradiction
  all_goals cases act
  · exact False.elim (Nat.lt_irrefl p.head better)
  simp only [Credit.commitHead] at better ⊢
  split at better <;> simp_all only [↓reduceIte] <;> omega

theorem chunk (valid : Valid g) (run : Reached g s) (edge : Step g s (.applyCredit x) t) :
    s.applied + g.chunk ≤ t.applied := by
  obtain ⟨pre,post,_⟩ := exactApply valid run edge
  rw [←pre,←post]
  cases edge with
  | applyCredit mem =>
    obtain ⟨fs,h⟩ := toTrace run
    exact large ((History.valid valid.positive (history valid h)).saved x mem)

theorem count (valid : Valid g) (run : Reached g s) (seg : Segment g s t xs)
    (done : Applied xs) : s.applied + xs.length * g.chunk ≤ t.applied := by
  induction seg with
  | initial => simp
  | @append a b _ op path step ih =>
    obtain ⟨x,eq⟩ := done ⟨a,op,b⟩ (by simp)
    change op = .applyCredit x at eq
    subst op
    have inc := chunk valid (reached run path) step
    have room := ih (fun f h => done f (by simp [h]))
    simp only [List.length_append,List.length_singleton,Nat.succ_mul]
    omega

/-- The selected application-only prefix together with its length
bound, a fresh observation *by w*, and a legal installation by w. -/
def Short (g : Spec n) (s : State n) (w : Warp) (i : Nat) :=
  ∃ (xs : List (Frame n)) (t : State n) (p : Payment) (v u : State n),
    Segment g s t xs ∧ Applied xs ∧ xs.length ≤ (s.issued - s.applied) / g.chunk ∧
      (s.issued - s.applied) / g.chunk ≤ g.cap / g.chunk ∧
      t.applied = s.issued ∧ Step g t (.observe w p) v ∧ v.observed w = s.issued ∧
      Step g v (.land w i) u ∧ u.installed i = true

/-- Any legal prelude with no advancing close is allowed. -/
def Possible (g : Spec n) (s : State n) (w : Warp) (i : Nat) :=
  ∃ (xs : List (Frame n)) (v u : State n), Segment g s v xs ∧ NoIncrease xs ∧
    Step g v (.land w i) u

theorem schedule (valid : Valid g) (run : Reached g s) (within : i < g.count)
    (hole : s.installed i = false) (room : i < s.issued + g.cap) : Short g s w i := by
  obtain ⟨t,xs,segment,only,paid,_⟩ := drain valid run
  have fixed := unchanged segment only
  have steps := count valid run segment only
  have small := (Nat.le_div_iff_mul_le valid.positive).mpr
    (show xs.length * g.chunk ≤ s.issued - s.applied by omega)
  have full : (s.issued - s.applied) / g.chunk ≤ g.cap / g.chunk := Nat.div_le_div_right (outstanding valid run)
  obtain ⟨p,v,u,poll,fresh,put,landed⟩ :=
    canInstall (reached run segment) w within (by rw [fixed.2.1,hole]) (by omega) valid.capacity
  exact ⟨xs,t,p,v,u,segment,only,small,full,paid,poll,fresh.trans paid,put,landed⟩

theorem allowed (short : Short g s w i) : Possible g s w i := by
  obtain ⟨xs,t,p,v,u,segment,only,_,_,_,poll,_,put,_⟩ := short
  refine ⟨_,v,u,segment.append poll,?_,put⟩
  intro f mem
  rcases List.mem_append.mp mem with prior|atEnd
  · exact only.quiet f prior
  obtain rfl := List.mem_singleton.mp atEnd
  intro close
  contradiction

theorem necessary (valid : Valid g) (run : Reached g s)
    (possible : Possible g s w i) : i < s.issued + g.cap := by
  obtain ⟨_,v,_,seg,quiet,put⟩ := possible
  have fixed := held valid run seg quiet
  have inv := control valid (reached run seg)
  have limit := Nat.le_trans (inv.acquired w) inv.applied
  cases put with
  | land _ _ room => omega

theorem localIff (valid : Valid g) (run : Reached g s) (within : i < g.count)
    (hole : s.installed i = false) (warp : Warp) :
    (Possible g s warp i ↔ i < s.issued + g.cap) ∧
    (Possible g s warp i ↔ Short g s warp i) :=
  ⟨⟨necessary valid run,fun h => allowed (schedule valid run within hole h)⟩,
   ⟨fun yes => schedule valid run within hole (necessary valid run yes),allowed⟩⟩

#assert_proof_axioms count
#assert_proof_axioms schedule
#assert_proof_axioms localIff
#print axioms localIff
end InFlight
