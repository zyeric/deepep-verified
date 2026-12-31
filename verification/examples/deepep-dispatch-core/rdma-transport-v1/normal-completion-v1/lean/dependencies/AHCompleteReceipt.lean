import AHRecognize

/-! For every actual B launch and every fair trace, all wrapped
tickets have unique receipts on the common completion clock. No
membership premise is needed for the native half. Any exact F2 prefix
through the mark reuses the same receipt. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace NativeVote
variable {h : Index} {l : Launch} {v' : Pair.Trace l}

structure PairOfUses (u : Run a) (d : D) (s : S) (r : R) (n i j q : Nat) : Prop where
  both : Finished u d s r q i ∧ Finished u d s r j n
  order : ∃ k m, k < i ∧ i < m ∧ m < n ∧ Inspect u d s r q k ∧ Inspect u d s r j m
  noFuture : ∀ k, k ≤ i → ¬ present (u.state k) d s j
  noPast : ∀ k, i < k → ¬ present (u.state k) d s q

theorem Receipt.uses (x : Receipt u d s i j h) (init : u.state 0 = World.initial a)
    (complete : Complete a (u.cut n)) (old : Reuses q j) (r : R) : PairOfUses u d s r n i j q := by
  have mark := x.install.fresh
  have a' := (x.all q old).2.2.1
  have limit : j < a.total d s := x.ticket ▸ a'.ticket
  have first : ∀ k, k ≤ i → ¬present (u.state k) d s j :=
    fun _ le claim => mark.1 (coveredMono u d s le claim.1)
  have last : ∀ k, i < k → ¬present (u.state k) d s q :=
    fun _ lt claim => claim.2 j old.1 old.2 (coveredMono u d s lt mark.2)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,early⟩ := x.hasAccess old r
  have late := finishAt init complete limit r
  refine ⟨⟨early,late⟩,?_,first,last⟩
  obtain ⟨k,_,lt,hi,seen,_⟩ := early
  obtain ⟨m,_,lo,small,checked,_⟩ := late
  exact ⟨k,m,by omega,Nat.lt_of_not_ge (fun le => first m le checked.2.2),by omega,seen,checked⟩

structure CompleteReceipt (u : Run a) (c d : D) (s : S) (n i j : Nat) (h : Index) : Prop where
  before : i < n
  paid : Receipt u d s i j h
  uses : ∀ q, Reuses q j → ∀ r, PairOfUses u d s r n i j q
  identified : ∀ m, i < m → ∀ p f, Coupled u c d m p f →
    Recognized u c d s i j h f ∧ AllOld u c d s m i j f
  generations : ∀ p f, Coupled u c d n p f → ∀ q, Reuses q j →
    ∀ r, Generations u c d s r n i j q f

theorem finish (init : u.state 0 = World.initial a) (complete : Complete a (u.cut n))
    (limit : j < a.total d s) (wrap : 4 ≤ j) (c : D) :
    ∃ i h, CompleteReceipt u c d s n i j h := by
  have endAt : (u.state n).ready d s = a.total d s := (complete.links d s).1
  have ready : covered (u.state n) d s j := .inl (Nat.lt_of_lt_of_eq limit endAt.symm)
  obtain ⟨i,early,mark⟩ := markBefore u d s init ready
  obtain ⟨h,paid⟩ := receipt init mark wrap
  exact ⟨i,h,early,paid,fun _ old => paid.uses init complete old,
    fun _ lt _ _ path => ⟨paid.recognized path lt,path.allOld lt mark wrap⟩,
    fun _ _ path _ old => path.generations complete (path.authorized path.reads early mark old.1 old.2)⟩

structure Audit (u : Run a) (c : D) (n : Nat) : Prop where
  base : Verdict u c n
  marks : ∀ d s i j, i < n → Mark u d s i j → 4 ≤ j → ∃ h, Receipt u d s i j h
  rows : ∀ d s i amount, i < n → At (issued u d s) i amount →
    ∀ r, ∃ poll write saved, Row u d s r i amount poll write saved
  done : Complete a (u.cut n) → ∀ d s j, j < a.total d s → 4 ≤ j →
    ∃ i h, CompleteReceipt u c d s n i j h

theorem audit (u : Run a) (cold : u.state 0 = World.initial a) (c : D) (n) : Audit u c n :=
  ⟨verdict u cold c n,fun _ _ _ _ _ mark wrap => receipt cold mark wrap,
    fun _ _ _ _ _ rise => issuedRows cold rise,
    fun done _ _ _ limit wrap => finish cold done limit wrap c⟩

theorem paired (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l) (fair : v.Fair) :
    (∀ c k, Audit (v.channel c) c k) ∧
    ∃ n, v.Finished n ∧ ∀ m, n ≤ m → ∀ c d s j, j < (l.slice c).total d s → 4 ≤ j →
      ∃ i h, CompleteReceipt (v.channel c) c d s m i j h ∧
        (Reads (v.channel c) d m ↔ ∃ p f, Completed (v.channel c) c d m p f ∧
          Recognized (v.channel c) c d s i j h f) := by
  obtain ⟨n,done⟩ := v.actualFinish cold fair
  refine ⟨fun c => audit _ (congrFun cold c) c,n,done,?_⟩
  intro m le c d s j limit wrap
  have endAt : Complete (l.slice c) ((v.channel c).cut m) := by
    change Complete _ ((v.state m c).cut _)
    rw [done.stays _ le]
    exact done.complete c
  obtain ⟨i,h,proof⟩ := finish (congrFun cold c) endAt limit wrap c
  refine ⟨i,h,proof,?_,?_⟩
  · intro ok
    obtain ⟨p,f,path⟩ := exactPrefix _ (congrFun cold c) c d m ok
    exact ⟨p,f,path.completed endAt,(proof.identified m proof.before p f path).1⟩
  rintro ⟨_,_,completed,_⟩
  exact completed.1.reads

#assert_proof_axioms Receipt.uses
#assert_proof_axioms audit
#assert_proof_axioms paired
#print axioms paired
end NativeVote
end Q1.Progress.CreditBridge.Lift
