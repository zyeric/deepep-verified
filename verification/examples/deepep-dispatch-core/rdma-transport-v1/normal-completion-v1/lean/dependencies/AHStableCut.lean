import AHStableIndex
import AHOperation

/-! The coordinates of a real installation, its covering vote and
every prior access can be selected from a finite tape before choosing
any continuation. Ordered argument: choose the clocks, then quantify
over every continuation and every exact path through the installation. -/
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

variable {v' : Run a} {h h' : NativeVote.Index}
  {amount poll write charge claim saved token : Nat} {f1 f2 : Nat → Nat}
  {e : N9.ForwarderBatch.Event}

open NativeVote (Receipt Row Index Recognized)
open NativeUse (Visit Times Operation)
variable {l : Launch} {p : List Attempt} {u' : Run (l.slice c)} {x' : World}
  {ts : Times}

def Continues (u : Run a) (p : List Attempt) :=
  u.state 0 = World.initial a ∧ Tape u p.length = p

def StableRow (a : Input) (d : D) (s : S) (r : R) (p : List Attempt)
    (q charge amount poll write saved : Nat) (ts : Times) :=
  ts.done < write ∧ write < poll ∧ poll < charge ∧
  ∀ v : Run a, Continues v p →
    Row v d s r charge amount poll write saved ∧
    (∀ f g y, Row v d s r charge amount f g y → f = poll ∧ g = write ∧ y = saved) ∧
    Visit v d s r q ts ∧
    (∀ other, Visit v d s r q other → other = ts) ∧
    ∀ c i f t xs o z, Occurs v c d i s f t xs o z → write ≤ i →
      ∀ k slot, ts.copy = some (k,slot) → Operation v c d s r xs q ts k slot

structure Stable (l : Launch) (c d : D) (s : S) (p : List Attempt)
    (i j : Nat) (h : Index) : Prop where
  inside : i < p.length
  binding : Address.Binding l c d s j h
  resident : ∀ u : Run (l.slice c), Continues u p →
    Receipt u d s i j h ∧
    (∀ k z, Receipt u d s k j z → k = i ∧ z = h) ∧
    ∀ m, i < m → ∀ t f, Coupled u c d m t f →
      Recognized u c d s i j h f ∧ AllOld u c d s m i j f
  voters : ∀ r, ∃ poll write saved, ∀ q, Reuses q j → ∃ ts,
    StableRow (l.slice c) d s r p q h.issue h.amount poll write saved ts

theorem Continues.same {v : Run a} (h : Continues u p) (h' : Continues v p) : Same u v p.length :=
  sameTape (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

theorem stable (prefixAt : Continues u' p) (lt : i < p.length) (install : Receipt u' d s i j h) :
    Stable l c d s p i j h := by
  refine ⟨lt,Address.binding install,?_,?_⟩
  · intro v agrees
    obtain ⟨receipt,only,_⟩ := install.fixed prefixAt.1 (prefixAt.same agrees) lt
    exact ⟨receipt,only,fun _ hi _ _ exactAt =>
      ⟨receipt.recognized exactAt hi,exactAt.allOld hi receipt.install.fresh receipt.wrap⟩⟩
  intro r
  obtain ⟨poll,write,saved,ballot⟩ := install.rows r
  refine ⟨poll,write,saved,?_⟩
  intro q old
  have smaller := Nat.lt_of_lt_of_le (install.all q old).1 install.covers.high
  obtain ⟨ts,early,access⟩ := NativeUse.visit (ballot.beforeUse smaller)
  refine ⟨ts,early,ballot.covers.prior,ballot.before,?_⟩
  intro v agrees
  have same := prefixAt.same agrees
  obtain ⟨_,_,fixed⟩ := install.fixed prefixAt.1 same lt
  obtain ⟨issue,app,read,pack,lock⟩ := install.order
  have first := ballot.covers.prior
  have second := ballot.before
  have chosen := access.transfer same (by omega)
  obtain ⟨claim,unique⟩ := fixed r _ _ _ ballot
  refine ⟨claim,unique,chosen,fun _ other => other.unique chosen,?_⟩
  intro c i f t xs o z occ before k slot on
  exact chosen.operation on occ (Nat.lt_of_lt_of_le early before)

theorem Stable.only {h' : Index} (x : Stable l c d s p i j h)
    (y : Stable l c d s p k j h') : i = k ∧ h = h' := by
  have seed : Continues (follow (l.slice c) p) p := ⟨rfl,preserved _ _⟩
  exact (x.resident _ seed).1.only (y.resident _ seed).1

theorem Stable.weaken {p' : List Attempt} (x : Stable l c d s p i j h) (tail : p <+: p') :
    Stable l c d s p' i j h := by
  let v := follow (l.slice c) p'
  have live : Continues v p' := ⟨rfl,preserved _ _⟩
  have old : Continues v p := by
    refine ⟨rfl,?_⟩
    have keep := congrArg (List.take p.length) live.2
    rw [Tape,←List.map_take,List.take_range,Nat.min_eq_left tail.length_le] at keep
    exact keep.trans (List.prefix_iff_eq_take.mp tail).symm
  exact stable live (Nat.lt_of_lt_of_le x.inside tail.length_le) (x.resident _ old).1

theorem fixedOfSlice (history : Slice l c p x') (wrap : 4 ≤ j) :
    covered x' d s j ↔ ∃ i h, Stable l c d s p i j h := by
  obtain ⟨u,init,eq,state⟩ := history.live
  have fits : Continues u p := ⟨init,eq⟩
  rw [←state]
  constructor
  · intro touched
    obtain ⟨i,lt,mark⟩ := markBefore u d s init touched
    obtain ⟨h,claim⟩ := NativeVote.receipt init mark wrap
    exact ⟨i,h,stable fits lt claim⟩
  rintro ⟨i,h,claim⟩
  exact coveredMono u d s claim.inside (claim.resident _ fits).1.install.fresh.2

#assert_proof_axioms stable
#assert_proof_axioms Stable.only
#assert_proof_axioms Stable.weaken
#assert_proof_axioms fixedOfSlice
#print axioms fixedOfSlice
end Q1.Progress.CreditBridge.Lift
