import AMAlong

/-! Each selected field dependency has two uniquely identified provider
events and the corresponding actual cause. No serial-order assumption
is made about either execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {p : Posting v} {i j : Event p}

def Sends (p : Posting v) (s : Source v n u) (i j : Event p) :=
  ∃ e f, Image p s i e ∧ Image p s j f ∧ s.g.x.cause e f

theorem selected (s : Source v n u) (cold : v.state 0 = Pair.initial B)
    (done : v.Finished n) (edge : FieldOrder.Edge p i j) : Sends p s i j := by
  cases edge with
  | input x f =>
    obtain ⟨a,eq⟩ := visit cold done x
    rw [← eq]
    exact ⟨_,_,.rd ⟨x.d,a,.data (.rdma f)⟩,.wr ⟨x.d,a,.work f⟩,
      ((s.provider x.d).flight.inbound a.row f).cause s.g.ok⟩
  | post x f =>
    obtain ⟨a,eq⟩ := visit cold done x.val
    obtain ⟨t,rfl⟩ := Cross.fields f
    have hit : p.done a.endAt = x := Subtype.ext eq
    rw [← hit]
    exact ⟨_,_,.rd ⟨x.val.d,a,.work t.field⟩,.wr ⟨x.val.d,a,.data (.slot t)⟩,
      (s.provider x.val.d).passage a.row t |>.outbound⟩
  | save x w =>
    obtain ⟨a,eq⟩ := ended cold done x
    rw [← eq]
    exact ⟨_,_,.rd ⟨x.issue.d,a,.data (.slot (.x w))⟩,.wr ⟨x.issue.d,a,.data (.tile w)⟩,
      ((s.provider x.issue.d).hidden a.row w).fill⟩
  | arg x w =>
    obtain ⟨a,eq⟩ := ended cold done x
    rw [← eq]
    exact ⟨_,_,.rd ⟨x.issue.d,a,.data (.tile w)⟩,.wr ⟨x.issue.d,a,.data (.output (.x w))⟩,
      ((s.provider x.issue.d).hidden a.row w).emit⟩
  | scalar x t f need =>
    obtain ⟨a,eq⟩ := ended cold done x
    rw [← eq]
    exact ⟨_,_,.rd ⟨x.issue.d,a,.data (.slot t)⟩,.wr ⟨x.issue.d,a,.data (.output f)⟩,
      ((s.provider x.issue.d).links.scalar a.row f t need).cause s.g.ok⟩

#assert_proof_axioms selected
#print axioms selected
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
