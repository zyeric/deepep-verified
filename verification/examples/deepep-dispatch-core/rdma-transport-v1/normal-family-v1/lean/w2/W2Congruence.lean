import W2LocalLanding
import W2Labels

/-! Finite observation without a successful extension. For both logical
deposit policies, the active records depend only on the initial state and
offers through this prefix. Each record contains its exact writer label
and the common timestamp from which active PO, cause and coherence follow. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open EveningC.SerialCut
open EveningC.Reuse.Projection (Op address source)
open W2.Open.Landing
open CommVerify.DeepEP.Normal (F Use XWord)
set_option maxHeartbeats 2700000
set_option maxRecDepth 16384
variable {B : Launch} {v w : Pair.Trace B} {n : Nat}
  (same : Viability.PairedSame v w n) (cold : v.state 0 = Pair.initial B)
  (a : ∀ d, Direct.Bytes B d) (m : Mode)
local notation "p0" => m.policy v
local notation "p1" => m.policy w
local notation "c1" => Eq.trans (Eq.symm (And.left same)) cold
local notation "t0" => trace a cold p0

private noncomputable def landing (v : Pair.Trace B) (d : D) (i : Op) :=
  Fact.mk (.inl (d,i)) (access v d i) (.inl (d,address i))
    (word v (a d) i) (double (mark v d i)) (.inl (d,source i))

private noncomputable def written (p : Posting v) (i : p.Written) (f : F) (k : Nat) :=
  Fact.mk (label p (deposit p i f)) .write
    (.inr (.inr (.inl (i.val.owner,i.val.j%4,f)))) (i.val.word a f)
    (2*k,3) (label p (deposit p i f))

theorem transfer (x : Event p0) (live : byCut t0 n x) :
    ∃ y : Event p1, fact a c1 p1 y = fact a cold p0 x := by
  have time := live.2
  rcases x with ⟨d,i⟩|buf|rest
  · change 2*(mark v d i).1 < 2*n at time
    obtain ⟨on0,data,when⟩ := sameLanding same (a d) i live.1 (by omega)
    refine ⟨.inl (d,i),?_⟩
    change landing a w d i = landing a v d i
    unfold landing
    rw [on0,data,when]
  · rcases buf with ⟨i,f⟩|⟨i,f⟩
    · change 2*i.start < 2*n at time
      exact ⟨fill p1 (i.across same (by omega)) f,rfl⟩
    change 2*i.start < 2*n at time
    exact ⟨pull p1 (i.across same (by omega)) f,rfl⟩
  rcases rest with left|right
  · rcases left with ⟨i,f⟩|⟨e,u⟩
    · change 2*(p0).tick i.val < 2*n at time
      have lt : (p0).tick i.val < n := by omega
      let j := i.val.across same (Nat.lt_of_le_of_lt ((p0).lower i.val i.property) lt)
      have yes := depositAcross same m i.val i.property lt
      let y : (p1).Written := ⟨j,yes.1⟩
      refine ⟨deposit p1 y f,?_⟩
      change written a p1 y f ((p1).tick j) = written a p0 i f ((p0).tick i.val)
      exact congrArg (written a p0 i f) yes.2
    change 2*e.last < 2*n at time
    exact ⟨take p1 (e.across same cold (by omega)) u,rfl⟩
  rcases right with tile|out
  · rcases tile with ⟨e,b⟩|⟨e,b⟩
    · change 2*e.last < 2*n at time
      exact ⟨store p1 (e.across same cold (by omega)) b,rfl⟩
    change 2*e.last < 2*n at time
    exact ⟨stage p1 (e.across same cold (by omega)) b,rfl⟩
  rcases out with ⟨e,f⟩|⟨e,f⟩
  · change 2*e.last < 2*n at time
    exact ⟨emit p1 (e.across same cold (by omega)) f,rfl⟩
  change 2*e.last < 2*n at time
  exact ⟨fetch p1 (e.across same cold (by omega)) f,rfl⟩

theorem forwards {z : Fact} (h : recorded a cold p0 n z) : recorded a c1 p1 n z := by
  obtain ⟨i,live,rfl⟩ := h
  obtain ⟨j,eq⟩ := transfer same cold a m i live
  refine ⟨j,⟨?_,?_⟩,eq⟩
  · change (fact a c1 p1 j).access ≠ .other
    rw [eq]
    exact live.1
  change (fact a c1 p1 j).time.1 < 2*n
  rw [eq]
  exact live.2

theorem localOnly : recorded a cold p0 n = recorded a c1 p1 n := by
  funext z
  exact propext ⟨forwards same cold a m,forwards (reverse same) c1 a m⟩

#assert_proof_axioms transfer
#assert_proof_axioms localOnly
#print axioms localOnly
end W2.Stream
