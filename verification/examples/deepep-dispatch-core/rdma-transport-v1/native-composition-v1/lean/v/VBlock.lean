import VScanner

/-! Constructive repairs. Each block is a predetermined list of scan attempts.
Its length is zero or at most 15. Only the last observation may be stale. -/
namespace Q1.Progress.Viability
variable {a : Input} {u : Run a} {m : Mode} {d e : D} {r : R} {i n k : Nat}

def Now (u : Run a) (i : Nat) := u.values i = current (u.cut i)

def Historical (u : Run a) (i : Nat) :=
  ∀ w l, (u.state i).asks a l (u.site i) = some w →
    ∃ j, j ≤ i ∧ w.value (u.cut j) = u.values i w l

def Policy (m : Mode) (u : Run a) (i : Nat) :=
  match m with
  | .fresh => Now u i
  | .history => Historical u i

/-- A restricted witness. An old value may only be a genuine initial
retirement bit. The necessity proof will allow arbitrary native reads. -/
def Simple (m : Mode) (u : Run a) (i : Nat) :=
  Now u i ∨ (m = .history ∧ ∀ w l, (u.state i).asks a l (u.site i) = some w →
    ∃ d r, w = .retired d r ∧ u.values i w l = 0)

theorem Simple.policy (h : Simple m u i) (cold : u.state 0 = World.initial a) :
    Policy m u i := by
  rcases h with now | ⟨rfl,old⟩
  · cases m with
    | fresh => exact now
    | history =>
      intro w l _
      exact ⟨i,Nat.le_refl i,by rw [show u.values i = _ from now]; rfl⟩
  · intro w l ask
    obtain ⟨d,r,rfl,zero⟩ := old w l ask
    exact ⟨0,Nat.zero_le _,by rw [zero,Run.cut,cold]; rfl⟩

theorem nowAt {k : Site} (hit : u.offer i = fresh k) : Now u i := by
  unfold Now Run.values
  rw [hit]
  exact World.latestValues _ _ _

def probe (m : Mode) (d : D) : Attempt :=
  ⟨.scan d,fun _ => if m = .history then some 0 else none⟩

def code (m : Mode) (d : D) (k : Nat) :=
  List.replicate k (fresh (.scan d)) ++ [probe m d]

def At {E : Type} (f : Nat → E) (n : Nat) (xs : List E) :=
  ∀ j, (hj : j < xs.length) → f (n+j) = xs[j]

theorem At.cons {E : Type} {f : Nat → E} {x : E} {xs : List E}
    (h : At f n (x :: xs)) : f n = x ∧ At f (n+1) xs := by
  refine ⟨h 0 (by simp),?_⟩
  intro i hi
  rw [show n+1+i = n+(i+1) from by omega]
  exact h (i+1) (by simp [hi])

theorem At.append {E : Type} {f : Nat → E} {xs ys : List E}
    (h : At f n (xs ++ ys)) : At f n xs ∧ At f (n+xs.length) ys := by
  constructor
  · intro j hj
    rw [h j (by simp; omega),List.getElem_append_left hj]
  · intro j hj
    rw [Nat.add_assoc,h _ (by simp [hj]),List.getElem_append_right (by omega)]
    simp

theorem retirementAsk (site : u.site i = .scan d) (live : ((u.state i).scan d).exited = false)
    (cur : ((u.state i).scan d).cursor = r.val) (off : ((u.state i).scan d).flags = none)
    (l : L) : (u.state i).asks a l (u.site i) = some (.retired d r) := by
  simp [site,World.asks,live,cur,off]

theorem probeZero (hit : u.offer i = probe .history d)
    {l : L} (ask : (u.state i).asks a l (u.site i) = some (.retired d r)) :
    u.values i (.retired d r) l = 0 := by
  unfold Run.site at ask
  unfold Run.values
  rw [hit] at ask ⊢
  simp [World.values,probe,show (u.state i).asks a l (.scan d) = _ from ask]

theorem scanAt (site : u.site i = .scan d) :
    (u.state (i+1)).scan d = ((u.state i).scan d).tick ((u.state i).ports d)
      (scanRead (u.values i) d) := by
  rw [u.next,site]
  simp only [World.advance,ite_true]

theorem scanStable (site : u.site i ≠ .scan d) :
    (u.state (i+1)).scan d = (u.state i).scan d := by
  rw [u.next]
  simp [World.advance,site]

theorem scanPorts (site : u.site i = .scan d) :
    (u.state (i+1)).ports = (u.state i).ports := by
  rw [u.next,site]
  rfl

theorem atTarget (hit : u.offer n = probe m d) (live : ((u.state n).scan d).exited = false)
    (last : phase ((u.state n).scan d) = 2 * r.val) (can : CanRead m ((u.state n).ports d) r) :
    Simple m u n ∧ Aligned ((u.state (n+1)).scan d) := by
  obtain ⟨cur,off⟩ := phase_here last
  have site : u.site n = .scan d := by rw [Run.site,hit]; rfl
  have asked := retirementAsk site live cur off
  rw [scanAt site]
  simp only [Scanner.tick,live,Bool.false_eq_true,cur,r.isLt,↓reduceIte,off,Fin.eta]
  cases m with
  | fresh =>
    have no : ((u.state n).ports d r).retired = false := can.resolve_left (by decide)
    exact ⟨.inl (nowAt hit),newVote _ _ _ r (by simp [no])⟩
  | history =>
    constructor
    · refine .inr ⟨rfl,?_⟩
      intro w l request
      obtain rfl := Option.some.inj (request.symm.trans (asked l))
      exact ⟨d,r,rfl,probeZero hit (asked l)⟩
    · exact newVote _ _ _ r (fun l => by simp [scanRead,probeZero hit (asked l)])

def Interior (u : Run a) (i : Nat) :=
  ∀ d, u.site i = .scan d → ((u.state i).scan d).cursor < 8

/-- n is the first step, k counts the probes *before* the chosen flag read. -/
theorem block (hit : At u.offer n (code m d k)) (live : ((u.state n).scan d).exited = false)
    (dist : phase ((u.state n).scan d) + k = 2 * r.val)
    (can : CanRead m ((u.state n).ports d) r) :
    Aligned ((u.state (n+k+1)).scan d) ∧
    ∀ i, n ≤ i → i < n+k+1 →
      u.site i = .scan d ∧ Interior u i ∧ Simple m u i ∧ (i < n+k → Now u i) := by
  induction k generalizing n with
  | zero =>
    have here : u.offer n = probe m d := hit 0 (by simp [code])
    obtain ⟨ok,done⟩ := atTarget here live dist can
    refine ⟨done,?_⟩
    intro i le lt
    have eq : i = n := by omega
    subst i
    have site : u.site n = .scan d := by rw [Run.site,here]; rfl
    refine ⟨site,?_,ok,fun h => False.elim (by omega)⟩
    intro e he
    obtain rfl := Site.scan.inj (site.symm.trans he)
    exact phase_lt (r := r) (by omega)
  | succ k ih =>
    rw [show code m d (k+1) = fresh (.scan d) :: code m d k from by
      simp [code,List.replicate_succ]] at hit
    obtain ⟨first,tail⟩ := hit.cons
    have site : u.site n = .scan d := by rw [Run.site,first]; rfl
    have lo : ((u.state n).scan d).cursor < 8 := phase_lt (r := r) (by omega)
    have step := phase_next live lo ((u.state n).ports d) (scanRead (u.values n) d)
    rw [←scanAt site] at step
    obtain ⟨done,all⟩ := ih tail step.2 (by omega) (by rw [scanPorts site]; exact can)
    rw [show n + (k+1) = n+1+k from by omega]
    refine ⟨done,?_⟩
    intro j le lt
    by_cases eq : j = n
    · subst j
      refine ⟨site,?_,.inl (nowAt first),fun _ => nowAt first⟩
      intro e he
      obtain rfl := Site.scan.inj (site.symm.trans he)
      exact lo
    exact all j (by omega) lt

#assert_proof_axioms atTarget
#assert_proof_axioms Simple.policy
#assert_proof_axioms block
end Q1.Progress.Viability
