import CoordinatorService

namespace N9.CoordinatorWindow.Witness
open N9.ForwarderBatch
open N9.CoordinatorWindow.Projected

def half (d : Fin 2) (r : Reader) : PublicationWindow (inputs d r) :=
  ⟨fun _ => 4, by intro s; rw [(geometry d r s).1]; decide⟩

def earlyRows (d : Fin 2) (r : Reader) : Nat := selected (inputs d r) (fun _ => 4)

theorem rowLimit (d : Fin 2) (r : Reader) : earlyRows d r ≤ rows r := by decide +revert

/-- At a fully drained publication window there can be no partial batch.
Its report and published NVL tail refer to the same prefix. -/
theorem windowTail {d : Fin 2} {r : Reader} {s : State}
    {w : PublicationWindow (inputs d r)}
    (run : Reached (inputs d r) s) (done : w.Drained s) :
    s.nvlPublished = selected (inputs d r) w.tail := by
  have bounds := (reached_invariant run).bounds
  have nvl := (reached_nvl_bounds run (formed d r).2.1).2
  have count := routeConservation run
  have head : s.rdmaHead = w.tail := funext done.heads
  cases phase : s.phase with
  | loop b | route b | waitCopy b =>
    simp only [State.batchBounds,phase] at bounds
    have lt := Nat.lt_of_lt_of_le bounds.positive bounds.fromTail
    rw [done.heads,done.tails] at lt
    exact (Nat.lt_irrefl _ lt).elim
  | publish => exact (done.notPublishing phase).elim
  | outer | poll | nvlRoom | retired =>
    have eq : s.nvlTail = s.nvlPublished := by
      simp only [phase] at nvl
      first | exact nvl | exact nvl.1
    rw [← eq]
    simpa only [decided,phase,head] using count

/-- Both stages use actual labeled owner histories, with the same prefix.
The witness selects the full-wait service branch, and full peer drains. -/
theorem stages (d : Fin 2) (r : Reader) :
    ∃ mid history last suffix,
      Run (inputs d r) mid history ∧
      mid.retiredBit = false ∧ mid.nvlPublished = earlyRows d r ∧
      (∀ s, mid.reportValue s = 4) ∧
      Run (inputs d r) last (history ++ suffix) ∧ last.phase = .retired := by
  let cfg := inputs d r
  let first := half d r
  let all := PublicationWindow.full cfg
  have init : Reached cfg (initial cfg) := .initial
  have good : (initial cfg).cacheHealthy := fun _ => Nat.le_refl _
  have within : ∀ s, (initial cfg).rdmaTail s ≤ first.tail s := fun _ => Nat.zero_le _
  have fits : ∀ s, first.tail s ≤ (initial cfg).rdmaHead s + cfg.rdmaCapacity :=
    fun _ => by change 4 ≤ 0 + 4; decide
  obtain ⟨mid,history,path,done,_⟩ :=
    first.advance_to_window (formed d r) init good within (PublicationWindow.resident_ready fits)
  have before : Run cfg mid history := path.original
  have midValid := before.reachable
  have openRow : mid.retiredBit = false := by
    cases h : mid.retiredBit
    · rfl
    · have ended := (reached_invariant midValid).retired.mp h
      have eq := retired_heads midValid (formed d r) ended 0
      rw [done.heads,(geometry d r 0).1] at eq
      change 4 = 8 at eq
      contradiction
  have healthy : mid.cacheHealthy := by intro s; rw [done.heads,done.tails]; exact Nat.le_refl _
  have inside : ∀ s, mid.rdmaTail s ≤ all.tail s := by
    intro s; rw [done.tails]; exact first.bounded s
  have resident : ∀ s, all.tail s ≤ mid.rdmaHead s + cfg.rdmaCapacity := by
    intro s
    rw [done.heads]
    change (inputs d r).total s ≤ 4 + 4
    rw [(geometry d r s).1]; decide
  obtain ⟨last,suffix,moves,finished,_⟩ :=
    all.advance_to_window (formed d r) midValid healthy inside (PublicationWindow.resident_ready resident)
  have after := moves.original.extend before
  refine ⟨mid,history,last,suffix,before,openRow,windowTail midValid done,
    fun s => (drained_reports midValid done s).1,after,?_⟩
  rcases finished.pendingOrRetired with ⟨s,pos⟩ | ended
  · have less := (remaining_pos_iff after.reachable (formed d r) s).mp pos
    rw [drained_inspected after.reachable finished] at less
    exact (Nat.lt_irrefl _ less).elim
  · exact ended

def policies : Policies := fun _ r => ⟨rows r,1,false⟩

def drained (n : Nat) : Batching.Ring := ⟨n,n,n,n,n⟩

theorem ringRun {d : Fin 2} {r : Reader} {n : Nat} (le : n ≤ rows r) :
    CommVerify.Reachable (Batching.Step (policies d r)) Batching.empty (drained n) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    let p := policies d r
    have step : Batching.Step p (drained n) (Batching.push p (drained n) 1) :=
      .send (h:=n) (Nat.le_refl _) (by change n+2 ≤ 4+n; omega) (by decide) le
    have pull : Batching.Step p (Batching.push p (drained n) 1)
        (Batching.pull p (Batching.push p (drained n) 1) (n+1)) :=
      .receive (Nat.lt_succ_self _) (Nat.le_refl _)
    have next : Batching.pull p (Batching.push p (drained n) 1) (n+1) = drained (n+1) := by
      simp [Batching.pull,Batching.push,Batching.Policy.notify,Batching.Policy.signal,p,
        policies,drained]
    exact next ▸ ((ih (by omega)).step step).step pull

def waiting : Cut :=
  ⟨fun _ _ => ⟨4,4,0,0⟩, fun _ _ _ => 4, fun _ _ => false, fun _ => false,
    fun d r => drained (earlyRows d r)⟩

def finished (h : Nat) : Cut :=
  ⟨fun _ _ => ⟨8,8,h,h⟩, fun _ _ _ => 8, fun _ _ => true, fun _ => true,
    fun _ r => drained (rows r)⟩

theorem midway : Valid policies waiting := by
  apply fromOwners
  · exact ⟨fun _ _ => by unfold Batching.Policy.valid; change 1 ≤ 1 ∧ 1 ≤ 3; decide,
      fun _ _ => rfl,fun d r => ringRun (rowLimit d r),fun _ _ => Nat.le_refl _,
      fun _ _ => Nat.le_refl _,fun _ _ => Nat.le_refl _,fun _ _ => by change 4 ≤ 8; decide,
      fun _ _ _ => Nat.zero_le _,fun _ _ _ => Nat.le_refl _,by simp [waiting]⟩
  · intro d r
    obtain ⟨mid,h,_,_,run,active,tail,report,_⟩ := stages d r
    exact ⟨mid,h,run,active.symm,funext fun s => (report s).symm,tail.symm⟩

theorem finalValid {h} (lo : 4 ≤ h) (hi : h ≤ 8) : Valid policies (finished h) := by
  apply fromOwners
  · exact ⟨fun _ _ => by unfold Batching.Policy.valid; change 1 ≤ 1 ∧ 1 ≤ 3; decide,
      fun _ _ => rfl,fun _ _ => ringRun (Nat.le_refl _),fun _ _ => Nat.le_refl _,
      fun _ _ => by change 8 ≤ h+4; omega,fun _ _ => Nat.le_refl _,fun _ _ => Nat.le_refl _,
      fun _ _ _ => hi,fun _ _ _ => Nat.le_refl _,fun _ _ _ => rfl⟩
  · intro d r
    obtain ⟨_,_,last,_,_,_,_,_,run,ended⟩ := stages d r
    have done := retiredTail run ended
    exact ⟨last,_,run,((reached_invariant run.reachable).retired.mpr ended).symm,
      funext fun s => (done.2 s).symm,done.1.symm⟩

theorem openCredit (d s : Fin 2) : Ready waiting (.issue d s) := by
  obtain ⟨run,_,op,issued,_⟩ := freshCredit midway d s (by change 4 < 8; decide)
    (fun _ => rfl) (by change 0+2 ≤ 4; decide)
  exact ⟨run,by rw [issued]; rfl⟩

/-- If only one owner is sampled from initialization, even every
other fresh report in this full ring is insufficient. -/
def masked : Cut := {waiting with reports := fun _ r _ => if r = 3 then 0 else 4}

theorem stale : (offer masked 0).exitVote = false ∧
    (offer masked 0).expectedAdd (activeLane 0) = none ∧
    (offer masked 0).expectedAdd (activeLane 1) = none ∧
    ((offer waiting 0).expectedAdd (activeLane 0)).map AtomicAdd.delta = some 4 := by
  decide +kernel

theorem noFinalReturnNeeded : Complete (finished 4) ∧
    (offer (finished 4) 0).exitVote = true ∧
    (offer (finished 4) 0).expectedAdd (activeLane 0) = none ∧
    ((finished 4).links 0 0).applied ≠ 8 := by
  have stopped : ∀ a, ¬ Ready (finished 4) a := by
    intro a
    cases a <;> simp [Ready,finished,drained]
  exact ⟨noStall (finalValid (by decide) (by decide)) stopped,
    voteEmpty 0 (fun _ => rfl),by decide,by decide⟩

theorem frozenFails : ¬ N9.CoordinatorWindow.Service (fun _ => waiting) := by
  intro fair
  obtain ⟨_,_,increase⟩ := fair (.issue 0 0) 0 (fun _ _ => openCredit 0 0)
  exact Nat.lt_irrefl _ increase


/-- Nonempty service witness on two projected cuts. It does not specify
the global interleaving within that interval. -/
def trace (t : Nat) : Cut := if t = 0 then waiting else finished 4

theorem served :
    (∀ t, Valid policies (trace t)) ∧ Advancing trace ∧ N9.CoordinatorWindow.Service trace := by
  refine ⟨?_,?_,?_⟩
  · intro t
    unfold trace; split
    · exact midway
    · exact finalValid (by decide) (by decide)
  · intro i j ij d r s
    unfold trace
    split <;> split
    · exact fun _ => Nat.le_refl _
    · have bound := rowLimit d r
      simp only [Fin.forall_fin_succ]
      change 4 ≤ (8:Nat) ∧ 4 ≤ (8:Nat) ∧ 0 ≤ (4:Nat) ∧ 0 ≤ (4:Nat) ∧ 4 ≤ (8:Nat) ∧
        0 ≤ (1:Nat) ∧ 0 ≤ (1:Nat) ∧ earlyRows d r ≤ rows r ∧ earlyRows d r ≤ rows r ∧
        earlyRows d r ≤ rows r ∧ _
      exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
        bound,bound,bound,fun k => Fin.elim0 k⟩
    · omega
    · exact fun _ => Nat.le_refl _
  · intro a t active
    have impossible : ¬ Ready (finished 4) a := by cases a <;> simp [Ready,finished,drained]
    have yes := active (t+1) (by omega)
    exact (impossible (by simpa [trace] using yes)).elim

theorem twoCuts : ∃ t, ∀ u, t ≤ u → Complete (trace u) :=
  eventuallyComplete served.1 served.2.1 served.2.2

#assert_proof_axioms twoCuts

#assert_proof_axioms stages
#assert_proof_axioms midway
#assert_proof_axioms finalValid
#assert_proof_axioms openCredit
#assert_proof_axioms noFinalReturnNeeded
#assert_proof_axioms stale
#assert_proof_axioms frozenFails
end N9.CoordinatorWindow.Witness
