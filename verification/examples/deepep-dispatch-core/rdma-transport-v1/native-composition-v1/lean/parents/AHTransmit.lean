import AHTags

/-! Only the successful release publishes a new bit. Cache reads are
mapped even when the attempt fails or returns an equal value. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open CommVerify
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat} {z : F}

def afterReads (u : Run a) (i : Nat) : World :=
  {u.state i with tx := fun s => {(u.state i).tx s with cache := ((u.state (i+1)).tx s).cache}}

def afterTx (u : Run a) (i : Nat) : World := {u.state i with tx := (u.state (i+1)).tx}

theorem exclusive {w w' : W} (p : Request u d s w i) (q : Request u d s w' i) : w = w' := by
  obtain ⟨t,fire,rfl,_⟩ := p
  obtain ⟨j,site,rfl,_⟩ := q
  rw [fire] at site
  cases site; rfl

theorem requests (u : Run a) (d : D) (s : S) (i : Nat) :
    let acts := pollTags a d s (u.state i) (u.values i) (u.site i)
    (acts = [] ∧ ∀ w, ¬ Request u d s w i) ∨
    ∃ w, Request u d s w i ∧ acts = [.observe w (u.values i (.credit d s) (activeLane d))] := by
  intro acts
  by_cases any : ∃ w, Request u d s w i
  · obtain ⟨w,h⟩ := any
    have load := (sampled u d s w h).2.1
    refine .inr ⟨w,h,?_⟩
    obtain ⟨t,site,rfl,_⟩ := h
    rw [site] at load
    simp [acts,site,pollTags,load]
  refine .inl ⟨?_,fun w h => any ⟨w,h⟩⟩
  unfold acts
  cases site : u.site i with
  | start p t =>
    simp only [pollTags]
    split
    · rename_i read
      obtain ⟨rfl,asked⟩ := read
      have lt : (activeLane d).val < 2 := d.isLt
      simp [World.asks,lt,lane_source_active] at asked
      obtain ⟨hit,off,prior,need⟩ := asked
      exact False.elim (any ⟨Input.warp t,t,site,rfl,⟨((a.mem d _ t).mp hit).1,off,prior⟩,hit,need⟩)
    · rfl
  | _ => rfl

theorem readMove (h : Fields d s (u.state i) z) (past : Past u d s i z)
    (ok : ReadAt u d i) (c : D) :
    ∃ y, Local (spec a c d s) z y (pollTags a d s (u.state i) (u.values i) (u.site i)) ∧
      Fields d s (afterReads u i) y := by
  rcases requests u d s i with ⟨silent,none⟩ | ⟨w,load,step⟩
  · rw [silent]
    refine ⟨_,Local.nil _ z,⟨h.lane,h.bits,h.sent,h.published,h.applied,?_,h.scanner,h.queue⟩⟩
    intro w; exact (h.cache w).trans (cacheFrame u d s w (none w)).symm
  obtain ⟨j,lt,credit⟩ := ok.credit s w load
  obtain ⟨p,mem,value⟩ := past.payments j lt
  have exactValue := value.trans credit
  let y : F := {z with cache := Completion.bind z.cache w ⟨p,some z.now⟩,now := z.now+1}
  have e : Step (spec a c d s) z (.observe w p) y := .observe mem
  refine ⟨y,?_,⟨h.lane,h.bits,h.sent,h.published,h.applied,?_,h.scanner,h.queue⟩⟩
  · rw [step,←exactValue]
    exact Local.single e (by intro _ _ bad; cases bad)
  intro k
  by_cases same : k = w
  · subst k
    have eq : y.observed w = p.amount := by simp [y,State.observed]
    exact eq.trans (exactValue.trans (sampled u d s w load).2.2.1)
  · have no := fun h' => same (exclusive h' load)
    have eq : y.observed k = z.observed k := by simp [y,State.observed,same]
    exact eq.trans ((h.cache k).trans (cacheFrame u d s k no).symm)

theorem unchangedBits (h : Fields d s (afterReads u i) z)
    (eq : (((u.state (i+1)).tx s).lane d).board = (((u.state i).tx s).lane d).board) :
    markTags a d s (u.state i) (u.state (i+1)) (u.site i) = [] ∧ Fields d s (afterTx u i) z := by
  refine ⟨?_,⟨h.lane,?_,h.sent,h.published,h.applied,h.cache,h.scanner,h.queue⟩⟩
  · cases u.site i <;> simp [markTags,covered,eq]
  · intro j; simpa only [covered,afterReads,afterTx,eq] using h.bits j

theorem markMove (init : u.state 0 = World.initial a)
    (h : Fields d s (afterReads u i) z) (c : D) :
    ∃ y, Local (spec a c d s) z y (markTags a d s (u.state i) (u.state (i+1)) (u.site i)) ∧
      Fields d s (afterTx u i) y := by
  cases attempt u d s i with
  | unchanged eq =>
    obtain ⟨off,same⟩ := unchangedBits h (congrArg Lane.board eq)
    exact ⟨z,by rw [off]; exact Local.nil _ _,same⟩
  | acquire t hit packed site free eq held =>
    obtain ⟨off,same⟩ := unchangedBits h eq
    exact ⟨z,by rw [off]; exact Local.nil _ _,same⟩
  | release t hit packed site held free marked =>
    let j := a.ticket d s t
    let w := Input.warp t
    have no : ¬covered (u.state i) d s j := (((u.sound i).tx s).lane d).holder _ held |>.2
    have yes : covered (u.state (i+1)) d s j := (marked j).mpr (.inr rfl)
    have absent : z.installed j = false := Bool.eq_false_iff.mpr (fun v => no ((h.bits _).mp v))
    have room : j < z.observed w + 4 := by
      have quiet : ¬Request u d s w i := by
        rintro ⟨_,k,_⟩; rw [site] at k; contradiction
      have eq : z.observed w = observed u d s w i := (h.cache w).trans (cacheFrame u d s w quiet)
      rw [eq]
      exact markRoom u d s init hit packed no
    let y : F := {z with installed := Completion.bind z.installed j true,now := z.now+1}
    have e : Step (spec a c d s) z (.land w j) y :=
      .land (a.ticket_lt hit) absent (by change j - z.observed w < 4; omega)
    refine ⟨y,?_,⟨h.lane,?_,h.sent,h.published,h.applied,h.cache,h.scanner,h.queue⟩⟩
    · rw [site]
      change Local _ z y (if s = s ∧ d = d ∧ ¬covered (u.state i) d s j ∧
        covered (u.state (i+1)) d s j then [.land w j] else [])
      rw [ite_eq_left ⟨rfl,rfl,no,yes⟩]
      exact Local.single e (by intro _ _ bad; cases bad)
    · intro k
      change Completion.bind z.installed j true k = true ↔ covered (u.state (i+1)) d s k
      rw [marked]
      by_cases same : k = j
      · subst k; simp [j]
      · have eq : (z.installed k = true) = covered (u.state i) d s k := propext (h.bits k)
        simp only [Completion.bind,ite_eq_right same,eq]
        exact (or_iff_left same).symm

theorem transmit (init : u.state 0 = World.initial a)
    (h : Fields d s (u.state i) z) (past : Past u d s i z) (ok : ReadAt u d i) (c : D) :
    ∃ y, Local (spec a c d s) z y (txTags u d s i) ∧ Fields d s (afterTx u i) y := by
  obtain ⟨y,first,middle⟩ := readMove h past ok c
  obtain ⟨v,last,done⟩ := markMove init middle c
  exact ⟨v,first.join last,done⟩

#assert_proof_axioms requests
#assert_proof_axioms transmit
end Q1.Progress.CreditBridge.Lift
