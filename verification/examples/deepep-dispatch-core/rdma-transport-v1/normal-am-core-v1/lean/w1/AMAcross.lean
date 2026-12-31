import AMRows
import W2CutAcross

/-! Observational equality across different continuations. If a cut
already carries every specified cell, no later choice can distinguish
the traces by this relation, even with access to its entire history.
The proof compares cells and actual rows, without identifying graphs,
events, controller states or acceptance outcomes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (Q F)
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting Event)
set_option maxRecDepth 65536
set_option maxHeartbeats 11500000

variable {B : Launch} {v z : Pair.Trace B} {k n : Nat} {u : DLayout.SharedInput B}
    {x y : Table} {d : D} {r : R} {s : S} {t j : Nat}

def LeftOnly (B : Launch) := ∀ d r s t, wants B d r s t → t < B.cut s

theorem earlyFull (cold : v.state 0 = Pair.initial B) (left : LeftOnly B)
    (finish : Complete (B.slice 0) ((v.channel 0).cut n))
    (good : Exact (v := v) u n x) : x = specification u := by
  funext d r s t j f a
  apply propext
  constructor
  · exact fun hit => (good.2.1 d r s t j f a hit).2.2
  rintro ⟨atJ,val⟩
  have want : wants B d r s t := (Output.mem B d r s t).mp (List.mem_of_getElem? atJ)
  have covered (c : D) (side : t < B.cut s ↔ c = 0) :
      Complete (B.slice c) ((v.channel c).cut n) := by
    have eq := side.mp (left d r s t want)
    subst c
    exact finish
  obtain ⟨_,e,actual,key,_⟩ := localRow cold want covered
  have eq : e.row B d r = j := ((Output.nodup B d r).getElem?_inj actual.address).mp
    (actual.source.trans ((congrArg some key).trans atJ.symm))
  exact (good.1 d r s t j f a).mpr ⟨⟨e,actual,key,eq⟩,val⟩

theorem hasAcross (cold : v.state 0 = Pair.initial B)
    (same : Viability.PairedSame v z n) (le : n ≤ k) (hit : Has v n d r s t j) :
    Has z k d r s t j := by
  obtain ⟨e,a,key,row⟩ := hit
  obtain ⟨_,path⟩ := Output.line cold a
  exact ⟨e,(W2Cut.lineAcross cold same le path).observed,key,row⟩

theorem exactAcross (cold : v.state 0 = Pair.initial B)
    (same : Viability.PairedSame v z n) (le : k ≤ n)
    (a : Exact (v := v) u k x) (b : Exact (v := z) u k y) : x = y := by
  have keep : Viability.PairedSame v z k :=
    ⟨same.1,fun _ lt => same.2 _ (Nat.lt_of_lt_of_le lt le)⟩
  have back : Viability.PairedSame z v k :=
    ⟨keep.1.symm,fun _ lt => (keep.2 _ lt).symm⟩
  funext d r s t j f val
  have rows : Has v k d r s t j ↔ Has z k d r s t j :=
    ⟨hasAcross cold keep (Nat.le_refl _),
      hasAcross (same.1.symm.trans cold) back (Nat.le_refl _)⟩
  exact propext ((a.1 d r s t j f val).trans
    ((and_congr rows Iff.rfl).trans (b.1 d r s t j f val).symm))

theorem fullAcross (cold : v.state 0 = Pair.initial B)
    (same : Viability.PairedSame v z n) (le : n ≤ k)
    (a : Exact (v := v) u n x) (all : x = specification u)
    (b : Exact (v := z) u k y) : y = specification u := by
  funext d r s t j f val
  apply propext
  constructor
  · exact fun hit => (b.2.1 d r s t j f val hit).2.2
  intro wanted
  have inX : x d r s t j f val := by rw [all]; exact wanted
  obtain ⟨row,data⟩ := (a.1 d r s t j f val).mp inX
  exact (b.1 d r s t j f val).mpr ⟨hasAcross cold same le row,data⟩

/-- The histories can arise from different executions with different
posting choices. The first may stay open forever. -/
theorem historyAcross (cold : v.state 0 = Pair.initial B)
    (same : Viability.PairedSame v z n) {A C : Nat → Table}
    (a : ∀ i, Exact (v := v) u i (A i)) (all : A n = specification u)
    (b : ∀ i, Exact (v := z) u i (C i)) : A = C := by
  funext i
  rcases Nat.le_total i n with le|le
  · exact exactAcross cold same le (a i) (b i)
  have self : Viability.PairedSame v v n := ⟨rfl,fun _ _ => rfl⟩
  exact (fullAcross cold self le (a n) all (a i)).trans
    (fullAcross cold same le (a n) all (b i)).symm

/-- An actual execution provided by the history construction, fixed
before the output time is selected. Its graph can also be used via
the stronger original witness interface. -/
theorem inhabitedRows (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) :
    ∃ X : Execution (Event p) Nat, ∀ k, Exact (v := v) u k (Cell X k) :=
  ⟨_,(fromHistory u cold (witness u cold p).2.1).outputs⟩

#assert_proof_axioms earlyFull
#assert_proof_axioms hasAcross
#assert_proof_axioms exactAcross
#assert_proof_axioms fullAcross
#assert_proof_axioms historyAcross
#assert_proof_axioms inhabitedRows
#print axioms historyAcross
end Q1.Progress.Output.Dispatch.Late.Night.AM
