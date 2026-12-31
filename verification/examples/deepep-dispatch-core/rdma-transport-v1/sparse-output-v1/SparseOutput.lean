import SparseRing
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map
variable (p : Map)

def userMeta (j : Nat) (b : Fin 2) : Event :=
  .aux (.read (.slot (Use.header 0 b).col) j 100000002 0)
def Output (X : Execution Event Nat) :=
  ∀ j, j < 26 →
    (∀ w, let u := consume j (.x w)
      X.readsFrom u = .aux (.write (.result (.x w)) j) ∧
      X.readValue u = Fused.Plan.archiveWord (8*(p.src j).val) (64+p.q j) w.val ∧
      X.readValue u = X.readValue (.nvl (.load j (.x w)))) ∧
    (∀ b, X.readValue (userMeta j b) = (if b.val = 0 then (p.src j).val else 129) ∧
      ∀ l, X.readValue (userMeta j b) = X.readValue (.nvl (.load j (.header l b)))) ∧
    ∀ k, let pair := (X.readValue (consume j (.id k)),X.readValue (consume j (.wt k)))
      pair = p.result (p.dst j) k ∧ pair = expected (p.arg j k) ∧
      pair = p.s.result (down X) j k

end Map
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h

variable {old : Body} {X : Execution Event Nat} (ok : Consistent (p.program old) X)
include ok

-- One physical output cell per scatter index and field. No clock
-- hypothesis is needed to classify its writers.
theorem unique {b j} (shape : (∃ k, b = Bank.result k) ∨ (∃ c, b = Bank.slot c))
    (hj : j < 26) (rd : p.Issued b j 100000002 0) :
    Exact (p.program old) X (.aux (.read b j 100000002 0)) (.aux (.write b j)) := by
  let u := Event.aux (.read b j 100000002 0)
  have valid : (p.program old).access u = .read := p.typed rd
  have wr := ok.rfIsWrite valid
  have eq := ok.rfSameAddress valid
  have same : X.readsFrom u = .aux (.write b j) := by
    cases e : X.readsFrom u with
    | nvl op => rw [e] at eq;cases eq
    | aux z =>
      rw [e] at wr eq
      obtain ⟨a,i,rfl,hi⟩ := p.written (e:=z) wr
      obtain ⟨rfl,cell⟩ := Prod.mk.inj (Sum.inr.inj eq)
      have id : i = j := by
        rcases shape with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact h.injectDst hi hj cell
        · exact h.injectDst hi.1 hj cell
      rw [id]
  exact ⟨same,(ok.valueAgreement valid).trans (congrArg (p.program old).writeValue same)⟩

theorem output (obs : p.s.Reports (down X)) (delivery : p.s.Delivery (down X)) :
    p.Output X := by
  have path : p.s.FitsRun p.s.payload old (down X) := ⟨projected ok,obs,delivery⟩
  intro j hj
  obtain ⟨words,header,columns⟩ := h.shape.received h.inputs path j (h.sizeAt hj)
  obtain ⟨hi,lo,_⟩ := h.token j hj
  have line := h.line j hj
  have mask : (p.s.row j).mask = 129 := by rw [line.2.2.2.1,Map.mask,ite_eq_left line.2.1]
  have out (k : Sink.Key) := h.unique ok (.inl ⟨k,rfl⟩) hj (.final j k hj)
  refine ⟨?_,?_,?_⟩
  · intro w
    have value := (out (.x w)).2
    have fromSlot := (h.shape.safe path j (h.sizeAt hj) (.x w)).2.2.1
    have link : X.readValue (consume j (.x w)) = (down X).readValue (.load j (.x w)) :=
      value.trans fromSlot.symm
    refine ⟨(out (.x w)).1,?_,link⟩
    rw [link,words,hi,lo]
  · intro b
    have val := (h.unique ok (.inr ⟨_,rfl⟩) hj (.metadata j b hj)).2
    have both (l) : X.readValue (userMeta j b) = (down X).readValue (.load j (.header l b)) :=
      val.trans (h.shape.safe path j (h.sizeAt hj) (.header l b)).2.2.1.symm
    refine ⟨?_,both⟩
    rw [both 0]
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact (header 0).1.trans hi
    · exact (header 0).2.trans mask
  · intro k
    have e : (X.readValue (consume j (.id k)),X.readValue (consume j (.wt k))) =
        expected (p.arg j k) := Prod.ext (out (.id k)).2 (out (.wt k)).2
    have s := (columns k).2
    rw [h.rank.1,(h.fields j hj k).1] at s
    exact ⟨e.trans (h.fields j hj k).2.symm,e,e.trans s.symm⟩

#assert_proof_axioms output
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
