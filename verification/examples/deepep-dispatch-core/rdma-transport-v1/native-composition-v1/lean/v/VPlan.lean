import VBlock

namespace Q1.Progress.Viability
variable {a : Input} {u : Run a} {m : Mode} {d e : D} {r : R} {i n k : Nat}

def target (m : Mode) (b : Scanner) (p : Ports) : Option R :=
  (List.finRange 8).find? (fun r => decide (phase b ≤ 2 * r.val ∧ CanRead m p r))

def plan (m : Mode) (d : D) (b : Scanner) (p : Ports) : List Attempt :=
  if Aligned b then [] else
    match target m b p with
    | none => []
    | some r => code m d (2 * r.val - phase b)

def repair (m : Mode) (x : World) (d : D) := plan m d (x.scan d) (x.ports d)
def Prepared (m : Mode) (x : World) (d : D) := Good m (x.scan d) (x.ports d)

instance (m x d) : Decidable (Prepared m x d) := by unfold Prepared; infer_instance

theorem short (m x d) : (repair m x d).length ≤ 15 := by
  unfold repair plan
  split
  · decide
  split
  · decide
  simp [code]
  omega

theorem chosen {b : Scanner} {p : Ports} (h : Window m b p) :
    ∃ j, target m b p = some j ∧ phase b ≤ 2 * j.val ∧ CanRead m p j := by
  cases eq : target m b p with
  | none =>
    obtain ⟨j,le,ok⟩ := h
    exact False.elim ((List.find?_eq_none.mp eq j (List.mem_finRange _)) (decide_eq_true ⟨le,ok⟩))
  | some j =>
    unfold target at eq
    have ok := List.find?_some eq
    exact ⟨j,rfl,of_decide_eq_true ok⟩

structure FixedBlock (m : Mode) (u : Run a) (d : D) (n k : Nat) : Prop where
  result : Aligned ((u.state (n+k)).scan d)
  moves : ∀ i, n ≤ i → i < n+k →
    u.site i = .scan d ∧ Interior u i ∧ Simple m u i ∧ (i+1 < n+k → Now u i)

theorem repairWorks (stop : ((u.state n).scan d).exited = true → Aligned ((u.state n).scan d))
    (ok : Prepared m (u.state n) d) (hit : At u.offer n (repair m (u.state n) d)) :
    FixedBlock m u d n (repair m (u.state n) d).length := by
  by_cases all : Aligned ((u.state n).scan d)
  · rw [show repair m (u.state n) d = [] from by simp [repair,plan,all]]
    exact ⟨all,fun _ lo hi => False.elim (by simp at hi; omega)⟩
  have live : ((u.state n).scan d).exited = false := Bool.eq_false_iff.mpr (fun e => all (stop e))
  obtain ⟨j,eq,le,can⟩ := chosen (Or.resolve_left ok all)
  let k := 2 * j.val - phase ((u.state n).scan d)
  have shape : repair m (u.state n) d = code m d k := by simp [repair,plan,all,eq,k]
  rw [shape] at hit ⊢
  obtain ⟨good,steps⟩ := block hit live (by unfold k; omega) can
  rw [show (code m d k).length = k+1 from by simp [code]]
  refine ⟨good,?_⟩
  intro i lo hi
  obtain ⟨site,interior,simple,earlier⟩ := steps i lo hi
  exact ⟨site,interior,simple,fun h => earlier (by omega)⟩

theorem FixedBlock.others (h : FixedBlock m u d n k) (different : e ≠ d) :
    (u.state (n+k)).scan e = (u.state n).scan e ∧
    (u.state (n+k)).ports = (u.state n).ports := by
  suffices aux : ∀ j, n ≤ j → j ≤ n+k → (u.state j).scan e = (u.state n).scan e ∧
      (u.state j).ports = (u.state n).ports from aux _ (by omega) (Nat.le_refl _)
  intro j lo
  induction lo with
  | refl => exact fun _ => ⟨rfl,rfl⟩
  | @step i hi ih =>
    intro le
    have site := (h.moves i hi le).1
    rw [scanStable (show u.site i ≠ .scan e from fun hit =>
      different (Site.scan.inj (hit.symm.trans site))),scanPorts site]
    exact ih (by omega)

theorem configured (x : World) (d : D) (b : Scanner) (p : Ports)
    (s : x.scan d = b) (t : x.ports d = p) :
    repair m x d = plan m d b p := by rw [repair,s,t]

/-- Reverse test directly in the native Run. -/
theorem prior (possible : ∀ f, ((u.state i).scan d).flags = some f →
      ((u.state i).scan d).cursor < 8)
    (now : m = .fresh → Now u i)
    (legal : u.site i = .scan d → ((u.state i).scan d).exited = false →
      ((u.state i).scan d).cursor = 8 → Votes ((u.state i).scan d))
    (after : Prepared m (u.state (i+1)) d) :
    Prepared m (u.state i) d := by
  unfold Prepared at after ⊢
  by_cases site : u.site i = .scan d
  · rw [scanAt site,scanPorts site] at after
    apply scanPast (((u.sound i).scan d).columns 0).cursorBound possible _ (legal site) after
    intro fresh j retired l
    rw [show u.values i = _ from now fresh,scanCurrent]
    exact retired
  · rw [scanStable site] at after
    rcases after with ok | win
    · exact .inl ok
    exact .inr (windowPast (Nat.le_refl _) (fun j => ((u.mono i).port d j).retired) win)

#assert_proof_axioms short
#assert_proof_axioms repairWorks
#assert_proof_axioms FixedBlock.others
#assert_proof_axioms prior
end Q1.Progress.Viability
