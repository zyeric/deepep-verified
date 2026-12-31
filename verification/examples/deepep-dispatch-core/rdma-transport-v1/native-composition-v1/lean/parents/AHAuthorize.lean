import AHMark
import AHScan

/-! An unqualified B sample may lie strictly between two actual endpoints.
A crossing is a real past payment sufficient for the sampled number. It is
not asserted to be the write read by the lane. Exactness needs membership. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

variable {a : Input} (u : Run a) (d : D) (s : S) {q i n m j v t : Nat} {r : R}

structure Support (r : R) (q i m : Nat) : Prop where
  fifo : Ticket u d s r i q
  witness : ∃ h k, h < k ∧ k < i ∧ Cross (report u d s r) h q ∧
    u.Stores d r s h (report u d s r (h+1)) ∧
    Finished u d s r q h ∧ RangeVote u d s r k m ∧ Since u d k i

structure Paid (q j v : Nat) : Prop where
  positive : q < v
  receipt : ∃ i b m, i < b ∧ b < j ∧ v ≤ m ∧
    Cross (applied u d s) b (v-1) ∧ At (applied u d s) b m ∧ u.site b = .apply d s ∧
    At (issued u d s) i m ∧ u.site i = .scan d ∧ issued u d s i + 2 ≤ m ∧
    (∀ k, At (issued u d s) k m → k = i) ∧
    ((∃ k, k < j ∧ At (applied u d s) k v) → m = v) ∧
    ∀ r, Support u d s r q i m

structure Authority (t i q : Nat) : Prop where
  token : t ∈ a.tokens d s
  location : u.site i = .start s t
  pack : Pack u s t i
  ticket : a.ticket d s t < a.total d s
  slot : q % 4 = a.ticket d s t % 4
  generation : q / 4 < a.ticket d s t / 4
  permits : a.ticket d s t < observed u d s (Input.warp t) (i+1) + 4
  history : ∃ j v, j ≤ i ∧ Sampled u d s (Input.warp t) j v ∧
    (∀ k, j < k → k ≤ i → ¬ Request u d s (Input.warp t) k) ∧
    (∀ k, j < k → k ≤ i+1 → observed u d s (Input.warp t) k = v) ∧ Paid u d s q j v

theorem beforeStore (cross : Cross (report u d s r) i q) : q < (atRow u d s r i).safe := by
  have lo : (atRow u d s r i).reported ≤ q :=
    Nat.le_trans (Nat.le_of_eq (ForwardCredit.fields _ _).1) cross.1
  have hi : q < (atRow u d s r (i+1)).reported :=
    Nat.lt_of_lt_of_eq cross.2 (ForwardCredit.fields _ _).1.symm
  rcases change u d s r i with same | ⟨e,_,step⟩
  · rw [same] at lo; omega
  generalize atRow u d s r i = x, atRow u d s r (i+1) = y at *
  cases step with
  | report => exact hi
  | _ => exact (Nat.not_lt_of_ge lo hi).elim

theorem support (init : u.state 0 = World.initial a)
    (rise : At (issued u d s) i m) (lt : q < m) (r : R) : Support u d s r q i m := by
  obtain ⟨k,prior,read,last⟩ := ballot u d s init rise r
  have zero : report u d s r 0 = 0 := by simp only [report,Run.cut,init]; rfl
  obtain ⟨h,early,cross⟩ := find zero (Nat.lt_of_lt_of_le lt read.2.2.1)
  exact ⟨ticket u d s r init rise lt,h,k,early,prior,cross,(realStore u d s r init cross).1,
    finished u d s r init (beforeStore u d s cross),read,last⟩

theorem paid (init : u.state 0 = World.initial a) (hi : q < v)
    (bound : v ≤ applied u d s j) : Paid u d s q j v := by
  have zero : applied u d s 0 = 0 := by rw [applied,init]; rfl
  obtain ⟨b,lt,cross⟩ := find zero (show v-1 < applied u d s j by omega)
  let m := applied u d s (b+1)
  have le : v ≤ m := by have h : v-1 < m := cross.2; omega
  have rise : At (applied u d s) b m := ⟨Nat.lt_of_le_of_lt cross.1 cross.2,rfl⟩
  obtain ⟨app,i,prior,issue,scan,only⟩ := credit u d s init rise
  refine ⟨hi,i,b,m,prior,lt,le,cross,rise,app,issue,scan,(close u d s issue).2.2.2.2,only,?_,
    support u d s init issue (Nat.lt_of_lt_of_le hi le)⟩
  rintro ⟨k,_,prev,eq⟩
  have same : k = b := once (f := applied u d s)
    (fun _ _ h => ((u.grows h).link d s).applied) (t := v-1)
    ⟨by omega,by omega⟩ cross
  subst k; exact eq

theorem authorized (init : u.state 0 = World.initial a) (pack : Pack u s t i)
    (hit : t ∈ a.tokens d s) (old : q < a.ticket d s t)
    (slot : q % 4 = a.ticket d s t % 4) : Authority u d s t i q := by
  have start := packSite u s pack
  have room := start.2.2 d hit
  obtain ⟨gap,gen⟩ := sameSlot old slot
  have paidOff : q < observed u d s (Input.warp t) (i+1) := by omega
  obtain ⟨j,before,read,last,fixed⟩ := origin u d s (Input.warp t) init
    (Nat.lt_of_le_of_lt (Nat.zero_le _) paidOff)
  exact ⟨hit,start.1,pack,a.ticket_lt hit,slot,gen,room,j,_,by omega,read,
    fun k lo hi => last k lo (by omega),fixed,paid u d s init paidOff read.2.2.2.1⟩

def Hold (i j : Nat) := (((u.state i).tx s).lane d).held = some j

theorem lockOrigin (init : u.state 0 = World.initial a) (held : Hold u d s n j) :
    ∃ l t, l < n ∧ u.site l = .mark s t d ∧ t ∈ a.tokens d s ∧ a.ticket d s t = j ∧
      ((u.state l).tx s).packed t = true ∧ (((u.state l).tx s).lane d).held = none ∧
      ∀ k, l < k → k ≤ n → Hold u d s k j := by
  induction n with
  | zero => unfold Hold at held; rw [init] at held; contradiction
  | succ n ih =>
    cases attempt u d s n with
    | unchanged same =>
      have earlier : Hold u d s n j := by simpa only [Hold,same] using held
      obtain ⟨l,t,lt,site,hit,ticket,on,none,all⟩ := ih earlier
      refine ⟨l,t,by omega,site,hit,ticket,on,none,?_⟩
      intro k low hi
      by_cases eq : k = n+1
      · subst k; exact held
      exact all k low (by omega)
    | acquire t hit on site free _ now =>
      exact ⟨n,t,Nat.lt_succ_self _,site,hit,Option.some.inj (now.symm.trans held),on,free,
        fun k low hi => by rw [show k = n+1 by omega]; exact held⟩
    | release _ _ _ _ _ free _ =>
      unfold Hold at held; rw [free] at held; contradiction

structure Installed (i j : Nat) : Prop where
  fresh : Mark u d s i j
  cleared : (((u.state (i+1)).tx s).lane d).held = none
  joined : ∃ t l p, p < l ∧ l < i ∧ t ∈ a.tokens d s ∧ a.ticket d s t = j ∧
    Pack u s t p ∧ u.site p = .start s t ∧
    u.site l = .mark s t d ∧ (((u.state l).tx s).lane d).held = none ∧
    (∀ k, l < k → k ≤ i → Hold u d s k j) ∧
    u.site i = .mark s t d ∧
    (∀ k, p < k → k ≤ i → observed u d s (Input.warp t) k =
      observed u d s (Input.warp t) (p+1)) ∧
    (∀ q, q < j → q % 4 = j % 4 → Authority u d s t p q)

theorem installed (init : u.state 0 = World.initial a) (mark : Mark u d s i j) :
    Installed u d s i j := by
  obtain ⟨t,hit,rfl,site,_,held,free⟩ := markSite u d s mark
  obtain ⟨l,t',lt,owner,routed,eq,packed,none,heldFor⟩ := lockOrigin u d s init held
  obtain rfl := Drop.sameToken hit routed eq.symm
  obtain ⟨p,early,pack⟩ := packBefore u s init packed
  refine ⟨mark,free,t,l,p,early,lt,hit,rfl,pack,(packSite u s pack).1,owner,none,heldFor,site,?_,
    fun _ old same => authorized u d s init pack hit old same⟩
  intro k lo hi
  exact retained u d s hit pack.2 lo (mt (coveredMono u d s hi) mark.1)

#assert_proof_axioms support
#assert_proof_axioms paid
#assert_proof_axioms authorized
#assert_proof_axioms installed
end Q1.Progress.CreditBridge
