import BReplayed

/-! The four-change allowance is necessary. Four distinct, effective
native steps can be represented by four lists that are all empty,
even along an actual fair execution of a nonempty launch. -/
namespace Q1.Progress.Native.Joint.Mapping.Zero
open CreditBridge
open Q1.Progress.Native.Joint.Empty (launch)

def p : List Choice :=
  [⟨0,fresh (.start 0 0)⟩,⟨0,fresh (.start 1 0)⟩,
   ⟨1,fresh (.start 0 0)⟩,⟨1,fresh (.start 1 0)⟩]

abbrev v := extend launch p

set_option maxRecDepth 10000 in
theorem silence : ∀ (i : Fin 4) (c d : D) (s : S),
    Lift.expected (v.channel c) d s i.val = [] := by decide +kernel

theorem freshAll : Clear v := by
  intro j c l
  by_cases le : 4 ≤ j
  · rw [show v.offer j = Pair.choose launch j from past p _ le]
    unfold Choice.atChannel
    split <;> rfl
  · have short : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases short with rfl|rfl|rfl|rfl <;> unfold Choice.atChannel <;> split <;> rfl

theorem keep (c d r) (i : Nat) (lt : i < 4) :
    (((v.channel c).state (i+1)).endp d r).window = (((v.channel c).state i).endp d r).window := by
  have short : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases short with rfl|rfl|rfl|rfl <;> rcases two c with rfl|rfl <;> rfl

theorem noFrames (c d : D) (n : Nat) (le : n ≤ 4) :
    Lift.Coupled (v.channel c) c d n (Lift.cold (launch.slice c) c d) [] := by
  induction n with
  | zero => exact .initial rfl
  | succ i ih =>
    have prev := ih (by omega)
    have ok := freshAll.full rfl c d i
    obtain ⟨z,fs,path,next,acts,_⟩ := prev.step ok
    have snapshot : Lift.Snapshot d ((v.channel c).state (i+1)) (Lift.cold (launch.slice c) c d) := by
      refine ⟨?_,fun r => (prev.snapshot.outputs r).trans (keep c d r i le).symm⟩
      intro s
      obtain ⟨k,eq⟩ := Lift.noAction prev.path path ((acts s).trans (silence ⟨i,le⟩ c d s))
      have f := next.sources s
      rw [eq] at f
      exact ⟨f.lane,f.bits,f.sent,f.published,f.applied,f.cache,f.scanner,f.queue⟩
    exact Lift.Coupled.more prev .initial snapshot (fun s => (silence ⟨i,le⟩ c d s).symm)

set_option maxRecDepth 14000 in
theorem allChanges : Potential.changes v 0 4 = [0,1,2,3] := by decide +kernel

theorem tight : Result v ∧ v.Fair ∧ (∀ i, i < 4 → Advance v (v.offer i).channel i) ∧
    ∃ l : Lines v, Eventually (Settled v l) ∧
      (∀ i, i ≤ 4 → ∀ c d, ((l.line c d).point i).frames = []) ∧
      (Potential.changes v 0 4).length = volume l 4 + 4 := by
  have fair : v.Fair := extendFair _ _
  have grow (i) (lt : i < 4) : Advance v (v.offer i).channel i := by
    have mem : i ∈ Potential.changes v 0 4 := by
      rw [allChanges]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact ((Potential.each (v := v) rfl _ _ _).mp mem).2.2
  have lines (c d) := Anchor.through (noFrames c d 4 (Nat.le_refl _)) (freshAll.full rfl c d)
  let l : Lines v := ⟨fun c d => (lines c d).choose⟩
  have all (i) (le : i ≤ 4) (c d) : ((l.line c d).point i).frames = [] := by
    obtain ⟨rest,eq,_⟩ := (l.line c d).later le
    have empty : ((l.line c d).point 4).frames = [] := (lines c d).choose_spec.2
    exact (List.append_eq_nil_iff.mp (eq.symm.trans empty)).1
  refine ⟨oneRun _ rfl,fair,grow,l,forever rfl _ fair,all,?_⟩
  simp only [allChanges,volume,Potential.twoEntries,size,all 4 (Nat.le_refl _)]
  rfl

theorem necessary : ¬ RoutedAll launch ∧
    ∃ l : Lines v, ∀ b, b < 4 → ¬ (volume l 0 + (Potential.changes v 0 4).length ≤ volume l 4 + b) := by
  obtain ⟨_,_,adv,l,_,_,eq⟩ := tight
  refine ⟨?_,l,fun _ _ => by omega⟩
  intro all
  obtain ⟨d,s,b,hit⟩ := visible all (adv 0 (by decide))
  rw [silence ⟨0,by decide⟩ _ d s] at hit
  contradiction

theorem missing (i : Nat) (early : i < 4) : Advance v (v.offer i).channel i ∧
    ∀ l : Lines v, ∀ d s b k, ¬ Location l (v.offer i).channel d s b i k := by
  refine ⟨tight.2.2.1 i early,?_⟩
  intro l d s b k position
  have h := position.event
  rw [silence ⟨i,early⟩ _ d s] at h
  contradiction

#assert_proof_axioms missing
#assert_proof_axioms necessary
#assert_proof_axioms tight
#assert_proof_axioms silence
#assert_proof_axioms freshAll
#assert_proof_axioms keep
#assert_proof_axioms noFrames
#assert_proof_axioms allChanges
end Q1.Progress.Native.Joint.Mapping.Zero
