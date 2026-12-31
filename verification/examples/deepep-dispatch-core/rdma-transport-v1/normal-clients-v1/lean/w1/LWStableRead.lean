import LWPrefixData

/-! Preserve actual read results across a change of future. The two
event types may differ, so compare the reader and its source by injective
labels, preserving both full records. No provider is needed on either side. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream
open _root_.W2.Mask (rd wr)
set_option maxRecDepth 65536
set_option maxHeartbeats 8200000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B)

def StableReads :=
  ∀ n, ∀ w : Pair.Trace B, ∀ same : Viability.PairedSame v w n,
    ∀ k, n ≤ k → ∀ mode : Mode,
    let start := same.1.symm.trans cold
    let p := mode.policy v
    let z := mode.policy w
    ∀ X : Execution (Event p) Nat, Consistent (prefixAt u.bytes cold p n) X →
      ∀ Y : Execution (Event z) Nat, Consistent (prefixAt u.bytes start z k) Y →
      ∀ i, (prefixAt u.bytes cold p n).access i = .read →
        ∃ j, (prefixAt u.bytes start z n).access j = .read ∧
          (prefixAt u.bytes start z k).access j = .read ∧
          _root_.W2.Stream.label z j = _root_.W2.Stream.label p i ∧
          (∀ j', _root_.W2.Stream.label z j' = _root_.W2.Stream.label p i → j' = j) ∧
          _root_.W2.Stream.fact u.bytes start z j = _root_.W2.Stream.fact u.bytes cold p i ∧
          _root_.W2.Stream.label z (Y.readsFrom j) = _root_.W2.Stream.label p (X.readsFrom i) ∧
          _root_.W2.Stream.fact u.bytes start z (Y.readsFrom j) = _root_.W2.Stream.fact u.bytes cold p (X.readsFrom i) ∧
          Y.readValue j = X.readValue i

theorem stableReads : StableReads u cold := by
  intro n w same k le mode
  dsimp only
  let start := same.1.symm.trans cold
  let p := mode.policy v
  let z := mode.policy w
  intro X ok Y yes i read
  have move (x : Event p) (live : byCut (_root_.W2.Stream.trace u.bytes cold p) n x) :
      _root_.W2.Stream.recorded u.bytes start z n (_root_.W2.Stream.fact u.bytes cold p x) := by
    have eq : _root_.W2.Stream.recorded u.bytes cold p n = _root_.W2.Stream.recorded u.bytes start z n :=
      (records u cold n mode).2.1 w same
    exact (congrFun eq _).mp ⟨x,live,rfl⟩
  obtain ⟨j,there,matched⟩ := move i (rd.mp read).1
  have atJ : (_root_.W2.Stream.trace u.bytes start z).access j = .read :=
    (congrArg Fact.access matched).trans (rd.mp read).2
  have later : (prefixAt u.bytes start z k).access j = .read :=
    rd.mpr ⟨(logical u start z).1.grows n k le j there,atJ⟩
  have name : _root_.W2.Stream.label z j = _root_.W2.Stream.label p i := congrArg Fact.name matched
  have src : _root_.W2.Stream.label z (Y.readsFrom j) = _root_.W2.Stream.label p (X.readsFrom i) := by
    rw [(_root_.W2.Stream.forced yes later).source,(_root_.W2.Stream.forced ok read).source]
    exact congrArg Fact.source matched
  obtain ⟨t,_,writer⟩ := move (X.readsFrom i) (wr.mp (ok.rfIsWrite read)).1
  have who : t = Y.readsFrom j := _root_.W2.Stream.uniqueLabel z t _ ((congrArg Fact.name writer).trans src.symm)
  subst t
  refine ⟨j,rd.mpr ⟨there,atJ⟩,later,name,
    fun _ e => _root_.W2.Stream.uniqueLabel z _ _ (e.trans name.symm),matched,src,writer,?_⟩
  exact (yes.valueAgreement later).trans ((congrArg Fact.value writer).trans
    (ok.valueAgreement read).symm)

#assert_proof_axioms stableReads
#print axioms stableReads
end Q1.Progress.Output.Dispatch.Late.PrefixData
