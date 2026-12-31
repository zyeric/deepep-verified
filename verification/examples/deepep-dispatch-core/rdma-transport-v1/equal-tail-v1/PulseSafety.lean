import PulseQueue
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape

def FitsRun (s : Shape) (x old : Body) (X : Execution Op Nat) :=
  Consistent (s.program x old) X ∧ s.Reports X ∧ s.Delivery X

-- Entire row, including all 32 metadata lanes. The ordinary X
-- service, ID and weight reads need protection under the same credit.
def Safe (s : Shape) (x old : Body) (X : Execution Op Nat) :=
  ∀ i, i < s.n → ∀ v : Use, let u := Op.load i v
    X.cause (.post (s.own i)) (.see (s.seen i)) ∧
    Exact (s.program x old) X u (.put i v.col) ∧
    X.readValue u = x i v.col ∧
    ∀ j, i < j → i%4 = j%4 → j < s.n →
      let p := Op.poll (s.origin (s.own j))
      let a := (s.row j).head
      s.paid a ∧ s.seen i ≤ a ∧ a ≤ j ∧ a < s.n ∧
      X.readsFrom p = .pay a ∧ X.cause u (.pay a) ∧ X.cause (.pay a) p ∧
      ∀ c, X.cause p (.put j c) ∧ X.cause u (.put j c)

end Shape

namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

variable {x old : Body} {X : Execution Op Nat} (path : s.FitsRun x old X)
include path

theorem delivered (i : Nat) (hi : i < s.n) (v : Use) :
    X.cause (.put i v.col) (.load i v) := by
  obtain ⟨ok,obs,localEdges⟩ := path
  have tail := (h.queue x old obs).acquired ok i hi
  exact ok.causeTrans (localEdges.publish i hi v.col)
    (ok.causeTrans tail (localEdges.ready i hi v))

theorem refund (i j : Nat) (lt : i < j) (eq : i%4 = j%4) (hj : j < s.n) (v : Use) :
    let u := Op.load i v
    let p := Op.poll (s.origin (s.own j))
    let a := (s.row j).head
    s.paid a ∧ s.seen i ≤ a ∧ a ≤ j ∧ a < s.n ∧
    X.readsFrom p = .pay a ∧ X.cause u (.pay a) ∧ X.cause (.pay a) p ∧
    ∀ c, X.cause p (.put j c) ∧ X.cause u (.put j c) := by
  obtain ⟨ok,obs,link⟩ := path
  have lo : 4 ≤ j := by omega
  have hi : i < s.n := by omega
  obtain ⟨a,paid,le,room,rf,value,_,edge⟩ := (h.queue x old obs).funded ok j lo hj
  have positive : 0 < (s.row j).head := by
    have := h.credit j lo hj
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := h.hit j hj
    omega
  have id : (s.row j).head = a := (obs.2 j hj positive).symm.trans value
  have small : i < a := by omega
  have enough := (h.preceding small paid).1
  have before : X.cause (.load i v) (.pay a) := by
    have done := link.depart i hi v
    rcases Nat.eq_or_lt_of_le enough with e|less
    · rwa [e] at done
    have po : (s.program x old).programOrder (.pay (s.seen i)) (.pay a) :=
      .ordered _ _ (h.place _ hi).2.2.2.2.2.1 paid less
    exact ok.causeTrans done (ok.programOrderCausal po)
  dsimp only
  rw [id]
  refine ⟨paid,enough,le,by omega,rf,before,edge,?_⟩
  intro c
  have right := link.reserve j lo hj c
  exact ⟨right,ok.causeTrans before (ok.causeTrans edge right)⟩

theorem protect (i j : Nat) (lt : i < j) (eq : i%4 = j%4) (hj : j < s.n) (v : Use) (c : Col) :
    X.cause (.load i v) (.put j c) :=
  ((h.refund path i j lt eq hj v).2.2.2.2.2.2.2 c).2

theorem exactLoad (i : Nat) (hi : i < s.n) (v : Use) :
    Exact (s.program x old) X (.load i v) (.put i v.col) := by
  have ok := path.1
  have rd : (s.program x old).access (.load i v) = .read := by simp [program,access,hi]
  have after := h.delivered path i hi v
  have rf := ok.readsFromUnique rd after
    ((s.versions x old v.col).classify ok i hi (u:=.load i v) rfl
      (fun j lt same => ok.causeTrans (h.delivered path j (by omega) v)
        (h.protect path j i lt same hi v v.col))
      (fun j lt same hj => h.protect path i j lt same hj v v.col))
  exact ⟨rf,(ok.valueAgreement rd).trans (congrArg (s.program x old).writeValue rf)⟩

theorem safe : s.Safe x old X := by
  intro i hi v
  have load := h.exactLoad path i hi v
  exact ⟨(h.queue x old path.2.1).acquired path.1 i hi, load,load.2,
    fun j lt eq hj => h.refund path i j lt eq hj v⟩

#assert_proof_axioms safe
end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
