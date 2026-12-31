import O1Selection

/-! No existence claim. Fix the native pair and the proposed plan first.
Derive matching at the very same channel and merged position in both directions. -/
namespace Q1.Progress.Output.Bridge
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {d c : D} {a : Safe.Plan}
  {r : R} {n : Nat} {e : Item}

structure Aligned (v : Pair.Trace B) (n : Nat) (d : D) (a : Safe.Plan) (r : R) : Prop where
  cold : v.state 0 = Pair.initial B
  done : Done v n
  input : InputMatch B d a
  visits : Follows v d a r n

def Matches (B : Launch) (d : D) (e : Item) (a : Safe.Plan) (r : R) (j : a.Event r) :=
  e.point.channel = j.1 ∧ e.point.index = j.2.val ∧
  (a.chan j.1).selectedAt r j.2 = (e.source,e.ticket) ∧ e.key B = a.key j ∧
  e.row B d r = a.row j

namespace Aligned
variable (h : Aligned v n d a r)
include h

theorem bound (c : D) : taken (v.channel c) d r n = (a.q c r).n := by
  have eq := ((a.valid c).route r).aligned.2.2.2.1
  rw [filtered h.cold h.done h.input h.visits,List.length_map,ledgerSize (congrFun h.cold c)] at eq
  exact eq

theorem matchAt (x : Actual v d r n e) (j : (a.q e.point.channel r).I)
    (atJ : e.point.index = j.val) : Matches B d e a r ⟨e.point.channel,j⟩ := by
  let c := e.point.channel
  have walk := (a.valid c).route r
  have first := walk.hit j
  rw [filtered h.cold h.done h.input h.visits,List.getElem?_map,← atJ,actualMark h.cold x] at first
  have same : ((a.chan c).path r).pos (a.chan c).p r j = (e.source,e.ticket) :=
    (Option.some.inj first).symm
  have use := (walk.position j).2.2
  rw [same] at use
  have packet := h.input.atTicket x.member x.locate
  have input : Chain.get (a.chan c).p e.source e.ticket =
      ⟨(B.slice c).first e.source+e.token,(B.slice c).flags e.source d e.token⟩ := by
    rw [Chain.get,packet]
    rfl
  dsimp only at use
  rw [input] at use
  have key : e.key B = a.key (r := r) ⟨e.point.channel,j⟩ := Prod.ext use.1 use.2
  exact ⟨rfl,atJ,same,key,sameRow (result h.cold h.done d r) (h.input.selects r) x _ key⟩

theorem forward (x : Actual v d r n e) :
    ∃ j : a.Event r, Matches B d e a r j ∧ ∀ k, Matches B d e a r k → k = j := by
  have lt : e.point.index < (a.q e.point.channel r).n := by
    rw [← h.bound]
    exact x.consumed
  let k : (a.q e.point.channel r).I := ⟨_,lt⟩
  have matched := h.matchAt x k rfl
  refine ⟨_,matched,fun j z => ?_⟩
  exact Safe.Credit.keyUnique a _ _ (z.2.2.2.1.symm.trans matched.2.2.2.1)

theorem backward (j : a.Event r) :
    ∃ e, Actual v d r n e ∧ Matches B d e a r j ∧
      ∀ f, Actual v d r n f → Matches B d f a r j → f = e := by
  rcases j with ⟨c,k⟩
  have on : Consumed v d r n ⟨c,k.val⟩ := Nat.lt_of_lt_of_eq k.isLt (h.bound c).symm
  obtain ⟨⟨p,s,q,t,i⟩,x,eq⟩ := origin h.cold on
  dsimp only at eq
  subst p
  have matchJ := h.matchAt x k rfl
  exact ⟨_,x,matchJ,fun f y z => y.byKey x (z.2.2.2.1.trans matchJ.2.2.2.1.symm)⟩
end Aligned

#assert_proof_axioms Aligned.forward
#assert_proof_axioms Aligned.backward
end Q1.Progress.Output.Bridge
