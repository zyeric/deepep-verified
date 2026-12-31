import W2PlusAll
import W2Client

/-! One and the same sparse customer gets a family for all marked
positions and a single endpoint for every completed cut. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family Ends)
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n}

def Coherent (q : Supplied u fit h done) : Prop :=
  ∃ seen, Family q.source.g.p q.source.g.x (Labels q.placed) seen ∧
    (∀ d c r, ∀ j : ((Consumer.plan (channels u h done fit) d).q c r).I,
      ∀ a k, seen k ((q.placed.received d).ingress (r := r) ⟨c,j⟩ a) ↔
        ((q.placed.received d).network c).clock.atHit r j a < k) ∧
    (∀ d, ∀ x : Direct.Row v d n, ∀ t, EveningC.At x t → ∀ f k,
      seen k ((q.source.m d).writer x (.output f)) ↔ t.finish < k) ∧
    (∀ k, n ≤ k → (∀ i, seen k i) ∧
      _root_.W2.Mask.program q.source.g.p (seen k) = q.source.g.p ∧
      _root_.W2.Mask.execution q.source.g.x (seen k) = q.source.g.x) ∧
    (∀ k, n ≤ k → ∀ p : Q1.Progress.Evening.Provider v k, ∀ endAt : v.Finished k,
      (W2.reindex q p endAt).source.g = q.source.g ∧
      (W2.reindex q p endAt).Checked ∧ W2.reindex (W2.reindex q p endAt) h done = q)

theorem assemble (q : Supplied u fit h done)
    (timing : Ends q.source.g.p q.source.g.x (Labels q.placed) n) :
    Coherent q := by
  obtain ⟨seen,w,final⟩ := timing
  refine ⟨seen,w,fun d c r j a => w.exactAt _ _ (allHits q d c r j a),
    fun d x _ ev f => w.exactAt _ _ (allRows q d x ev f).2,final,?_⟩
  exact fun _ _ p e => ⟨W2.preserve q p e,(W2.reindex q p e).checked,W2.inverse q p e⟩

theorem consistent (fit : ∀ d, Output.Evening.Fits B d)
    (h : Q1.Progress.Evening.Provider v n) (done : v.Finished n) (a : Source v n u) :
    Coherent (product fit h done a) :=
  assemble _ (simultaneous fit h done a)

theorem actualFamily :
    ∃ n, ∃ cut : Cut Wrap.v n, ∃ h : Q1.Progress.Evening.Provider Wrap.v n,
    ∃ a : Source Wrap.v n Wrap.input, Wrap.Witness h cut.done a ∧
    (∃ q : Supplied Wrap.input Wrap.fits h cut.done,
      Entrance.SameGraph Wrap.input Wrap.fits h cut.done a q ∧ Wrap.Confirmed q ∧
      q.Indexed ∧ q.Public) ∧ Ingress.AtWitness a h cut.done ∧
    let p := product Wrap.fits h cut.done a
    Coherent p ∧ Wrap.Confirmed p ∧ p.Indexed ∧ p.Public ∧
    ¬ Ordered.Bracket (p.placed.view (rings Wrap.input h cut.done Wrap.fits))
      p.source.write p.source.read ∧
    ¬ Ordered.XFlow (p.placed.view (rings Wrap.input h cut.done Wrap.fits))
      p.observers p.source.m p.source.write p.source.read := by
  obtain ⟨n,cut,h,a,wit,client,ok⟩ := Sparse.active
  exact ⟨n,cut,h,a,wit,client,Ingress.onWitness a h cut.done wit,
    consistent Wrap.fits h cut.done a,ok⟩

#assert_proof_axioms assemble
#assert_proof_axioms consistent
#assert_proof_axioms actualFamily
#print axioms actualFamily
end Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
