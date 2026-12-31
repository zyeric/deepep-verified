import EBSBlock
import EBSVote

/-! Prefix simulation. The book has a single common index for all eight
readers of this source. It remembers each earlier report as a legal operand,
even across unrelated global attempts and non-advancing closes. -/
namespace Q1.Progress.Output.Evening.Sender
open CommVerify.DeepEP.Normal
open CreditBridge (board)
open Extra.Fifo (report Cross)

variable {a : Input} {u : Run a} {d : D} {s : S} {g : Config}
  {i n : Nat} {z : Book} {b : Scanner}

def Clocked (g : Config) (u : Run a) (d : D) (s : S) (i : Nat) :=
  ∀ r k, Cross (report u d s r) i k → g.finish r k = i

def charges (u : Run a) (d : D) (s : S) (n : Nat) : List Chain.Channel.Grant :=
  let f := Extra.Fifo.issued u d s
  (List.range n).filterMap fun k => if f k < f (k+1) then some (f (k+1),k) else none

theorem chargeStep (u : Run a) (d : D) (s : S) (i : Nat) :
    charges u d s (i+1) = charges u d s i ++
      addition i ((board u d i).issued s) ((board u d (i+1)).issued s) := by
  unfold charges
  dsimp only
  rw [List.range_succ,List.filterMap_append]
  simp only [List.filterMap_cons,List.filterMap_nil,addition,Extra.Fifo.issued,board]
  by_cases rise : ((u.state i).scan d).issued s < ((u.state (i+1)).scan d).issued s <;>
    simp [rise]

theorem limit (u : Run a) (d : D) (s : S) (r : R) (i : Nat) :
    report u d s r i ≤ a.total d s :=
  Nat.le_trans ((u.valid i).inspected d r s) ((u.sound i).tailBound d s)

theorem advanceRows (h : View s b ((u.state i).ports d) z) (seen : Stored u d s i z)
    (time : z.clock ≤ i) (size : g.count = a.total d s) (mark : Clocked g u d s i) :
    ∃ y, Played g (rows u d s i) z y ∧ View s b ((u.state (i+1)).ports d) y ∧
      y.clock ≤ i+1 ∧ y.issues = z.issues ∧ Stored u d s (i+1) y := by
  let r := actor (u.site i)
  have bound : report u d s r (i+1) ≤ g.count := (size.symm ▸ limit u d s r (i+1))
  have live (rise : report u d s r i < report u d s r (i+1)) : retired u d r i = false := by
    apply Bool.eq_false_iff.mpr
    intro stopped
    have endAt : report u d s r i = a.total d s :=
      (((u.valid i).owners d r).ended stopped).2.2 s
    omega
  have endAt (gone : retired u d r (i+1) = true) : report u d s r (i+1) = g.count :=
    ((((u.valid (i+1)).owners d r).ended gone).2.2 s).trans size.symm
  obtain ⟨x,first,mid,clk,bills,kept,latest⟩ :=
    endorsement (q := (u.state (i+1)).ports d) (r := r) (g := g) h time
      (seen i (Nat.le_refl _)) (fun k diff => (untouched u d s diff).1)
      (((u.mono i).port d r).report s) live bound (fun k low high => mark r k ⟨low,high⟩)
  obtain ⟨y,second,valid,same,issues,stored⟩ :=
    departure (r := r) mid (fun k diff => (untouched u d s diff).2)
      (((u.mono i).port d r).retired) endAt
  refine ⟨y,join first second,valid,Nat.le_trans (Nat.le_of_eq same) clk,issues.trans bills,?_⟩
  intro j le k
  rw [stored]
  by_cases eq : j = i+1
  · subst j; exact latest k
  exact kept k _ (seen j (by omega) k)

structure Prefix (g : Config) (u : Run a) (d : D) (s : S) (n : Nat) (z : Book) : Prop where
  played : Played g (tape u d s n) {} z
  view : View s (board u d n) ((u.state n).ports d) z
  seen : Stored u d s n z
  clock : z.clock ≤ n
  entries : Chain.Channel.entries z = charges u d s n

theorem initial (g : Config) (init : u.state 0 = World.initial a) (d : D) (s : S) :
    Prefix g u d s 0 {} := by
  refine ⟨rfl,?_,?_,Nat.le_refl _,rfl⟩
  · rw [board,init]
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro j le r
    obtain rfl : j = 0 := by omega
    rw [report,Run.cut,init]
    exact List.mem_singleton_self _

theorem next (init : u.state 0 = World.initial a) (size : g.count = a.total d s)
    (chunk : g.chunk = 2) (h : Prefix g u d s i z) (ok : Asked u d s i)
    (mark : Clocked g u d s i) :
    ∃ y, Prefix g u d s (i+1) y := by
  obtain ⟨x,vote,mid,time,kept,bills⟩ := scan init ok h.view h.seen h.clock chunk
  have seen : Stored u d s i x := by
    intro j le r
    rw [kept]
    exact h.seen j le r
  obtain ⟨y,row,view,clock,same,stored⟩ := advanceRows mid seen time size mark
  have eq : Chain.Channel.entries y = Chain.Channel.entries x := by
    unfold Chain.Channel.entries
    rw [same]
  refine ⟨y,⟨?_,view,stored,clock,?_⟩⟩
  · rw [tapeStep]
    exact join h.played (join vote row)
  · rw [eq,bills,h.entries,chargeStep]

theorem replayCuts (init : u.state 0 = World.initial a) (size : g.count = a.total d s)
    (chunk : g.chunk = 2) (reads : ∀ i, i < n → Asked u d s i)
    (mark : ∀ i, i < n → Clocked g u d s i) :
    ∃ z, Prefix g u d s n z := by
  induction n with
  | zero => exact ⟨_,initial g init d s⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih (fun i lt => reads i (by omega)) (fun i lt => mark i (by omega))
    exact next init size chunk h (reads n (Nat.lt_succ_self _)) (mark n (Nat.lt_succ_self _))

#assert_proof_axioms advanceRows
#assert_proof_axioms next
#assert_proof_axioms replayCuts
#print axioms replayCuts
end Q1.Progress.Output.Evening.Sender
