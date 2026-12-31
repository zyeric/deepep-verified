import W2PlusMerge
import W2PlusConsumer

/-! Close at *every* completion, including an earlier one than the cut
used to construct a product. Outside completion the prescribed prefix
is the least cause- and RF-closed one. Thus unlabelled events are never
arbitrarily prepended to the observation calendar. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family Window build exactRestriction criterion entire program execution)
open W2PO.Sparse.Window (PointAt Label)
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000
variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {u : DLayout.SharedInput B}
  {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
  {done : v.Finished n} {b : Consumer.Both v n u}

theorem lastRow (endN : v.Finished n) (stop : v.Finished k) {d c : D} {r : R}
    (z : PointAt b d c r) : z.ticks.finish < k := by
  obtain ⟨e,_,present,m,_⟩ := (b d).anchored c r z.index
  have lt := (CompletedCuts.actual endN.complete stop.complete present).consumed
  change e.point.index < taken (v.channel e.point.channel) d r k at lt
  rw [m.1,m.2.1] at lt
  exact crosses (takenMono _ _ _) z.crossesAt lt

theorem lastB (endN : v.Finished n) (stop : v.Finished k) (z : Label b) : z.whenAt < k := by
  have lt := lastRow endN stop z.row
  unfold Label.whenAt
  cases z.face
  · exact Nat.lt_trans z.row.earlier lt
  exact lt

theorem lastC (endN : v.Finished n) (stop : v.Finished k) (a : Source v n u)
    {i t} (ev : Named a i t) : t < k := by
  obtain ⟨d,x,c,e,op,_,rfl⟩ := ev
  have lt : c.finish < k := crosses (takenMono _ _ _) e.path.finish
    (CompletedCuts.actual endN.complete stop.complete x.actual).consumed
  have ord := e.ordered
  cases op <;> simp only [Op.tick] <;> omega

variable (q : Supplied u fit h done)

theorem last (stop : v.Finished k) {i t} (ev : Combined q i t) : t < k := by
  rcases ev with ⟨z,_,rfl⟩|ev
  · exact lastB done stop z
  exact lastC done stop q.source ev

def prefixAt (k : Nat) (i : q.source.g.E) : Prop :=
  v.Finished k ∨ Window q.source.g.p q.source.g.x (Combined q) k i

structure AllCuts : Prop where
  family : Family q.source.g.p q.source.g.x (Combined q) (prefixAt q)
  least : ∀ seen, Family q.source.g.p q.source.g.x (Combined q) seen →
    (∀ k, v.Finished k → ∀ i, seen k i) → ∀ k i, prefixAt q k i → seen k i
  projects : ∀ k m, k ≤ m →
    program (program q.source.g.p (prefixAt q m)) (prefixAt q k) =
      program q.source.g.p (prefixAt q k) ∧
    execution (execution q.source.g.x (prefixAt q m)) (prefixAt q k) =
      execution q.source.g.x (prefixAt q k)
  full : ∀ k, ∀ p : Q1.Progress.Evening.Provider v k, ∀ stop : v.Finished k,
    (∀ i, prefixAt q k i) ∧
    program q.source.g.p (prefixAt q k) = (reindex q p stop).source.g.p ∧
    execution q.source.g.x (prefixAt q k) = (reindex q p stop).source.g.x ∧
    (reindex q p stop).source.g = q.source.g ∧
    Late.OutputAt (reindex q p stop) ∧ reindex (reindex q p stop) h done = q

theorem universal (ok : Complete q) : AllCuts q := by
  obtain ⟨s,f,_⟩ := ok
  have g := build q.source.g.ok ((criterion q.source.g.ok).mp ⟨s,f⟩)
  have cal : Family q.source.g.p q.source.g.x (Combined q) (prefixAt q) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i t mark k
      exact ⟨fun z => z.elim (fun stop => last q stop mark) (g.exactAt i t mark k).mp,
        fun lt => .inr ((g.exactAt i t mark k).mpr lt)⟩
    · intro m k le i hit
      exact hit.imp (fun stop => Q1.Progress.Native.persists v h.cold stop le) (g.grows m k le i)
    · intro k i j step hit
      exact hit.imp_right (g.past k i j step)
    intro k
    apply (exactRestriction q.source.g.ok).mpr
    intro r hit rd
    exact hit.imp_right (fun live => ((exactRestriction q.source.g.ok).mp (g.check k)) r live rd)
  refine ⟨cal,?_,fun _ _ le => cal.projects le,?_⟩
  · intro seen check full k i hit
    exact hit.elim (fun stop => full k stop i) (fun z => check.least q.source.g.ok z)
  intro k p stop
  have all : ∀ i, prefixAt q k i := fun _ => .inl stop
  obtain ⟨pr,ex⟩ := entire all q.source.g.p q.source.g.x
  obtain ⟨eq,out,_,rev,_⟩ := W2.Consumer.atCutOf q p stop
  exact ⟨all,pr,ex,eq,out,rev⟩

#assert_proof_axioms lastRow
#assert_proof_axioms lastB
#assert_proof_axioms lastC
#assert_proof_axioms last
#assert_proof_axioms universal
#print axioms universal
end Q1.Progress.Output.Dispatch.W2.Full
