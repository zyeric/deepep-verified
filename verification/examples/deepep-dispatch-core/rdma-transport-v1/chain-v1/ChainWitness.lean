import ChainMemory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

open CommVerify.Transport CommVerify.ProxySnapshot
namespace Channel.Mem
variable {a : Channel} (ch : D) (value : Nat → ByteIx → Nat) (init : Nat → Nat)
  (h : a.Valid) (s : D)

-- A synthetic fabric with a block of sequence numbers per logical cut.
-- Distinct writes released by one notification use distinct offsets.
theorem land : (plane ch value init h s).Land ch value := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun i _ => Nat.le_of_lt (h.window s 0 i).1,?_⟩
  let width := a.n s + 1
  let queue : Queue := ⟨s.val,ch.val,0,0⟩
  refine ⟨⟨fun _ u => u*width,fun _ u => u*width⟩,?_⟩
  intro i
  let cut := (a.tx s i).posted
  let start := (cut-1)*width
  have hi : 0 < cut := Nat.zero_lt_of_lt (h.window s 0 i).1
  have eq : cut*width = start+width := by
    unfold start;rw [← Nat.succ_mul,show (cut-1).succ=cut by omega]
  refine ⟨⟨⟨queue,start+a.n s⟩,cut,a.n s⟩,?_,?_,i.isLt,Nat.le_refl _,?_⟩
  · change start+a.n s < cut*width;rw [eq];exact Nat.lt_succ_self _
  · intro app;exact Nat.le_of_lt app
  · intro b
    refine ⟨⟨⟨queue,start⟩,a.n s,i.val⟩,⟨i.isLt,rfl,Nat.le_refl _⟩,?_⟩
    intro u earlier
    change start+i.val < u*width at earlier
    change cut ≤ u
    by_cases p : u ≤ cut-1
    · have : u*width ≤ start := Nat.mul_le_mul_right _ p
      omega
    · omega

theorem look : (plane ch value init h s).Look a.serial := by
  refine ⟨?_,fun _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ _ => rfl⟩
  intro r data i b act
  obtain ⟨_,low,high⟩ := h.window s r i
  have time := (((h.txOrder s).2.2 r).2 i).2.2.1
  have le : (a.rx r s i).inspect ≤ (view r data i b).served := by
    cases data <;> simp [view,serial]
  refine ⟨?_,rfl,?_,Nat.le_trans (Nat.le_of_lt low) le,
    ⟨Nat.le_of_lt time,le,le,fun _ => Nat.le_refl _⟩,.inl rfl⟩
  · change kind (take r data i b) = .read
    cases data <;> simp [needed] at act <;> simp [kind,act]
  · intro z rel
    change kind (put i b) = .write ∧ kind z = .write ∧
      address ch (put i b) = address ch z ∧ number (put i b) < number z at rel
    obtain ⟨_,_,same,lt⟩ := rel
    cases z <;> simp [number] at lt
    rename_i j t _
    have slot := ((Walk.aliases _ _ _ _ _ _ _ h.cap _ _).mp same).2.2.1
    exact Nat.lt_trans high (Nat.lt_trans (h.earlier s r i j lt slot) (h.window s r j).1)

#assert_proof_axioms land
#assert_proof_axioms look
end Channel.Mem
end CommVerify.DeepEP.Normal.Chain
