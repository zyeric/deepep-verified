import O1Core
import BContract
import BIdentity
import BClock

/-! The same terminal or prefix, extended upstream to packing and the
per-ticket bitmap release. All choices use the original global index.
The B contract consumes A's history at that channel and time. -/
namespace Q1.Progress.Output
open Native.Joint (Chosen Installation Token)
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {e : Item} {d : D} {r : R}

structure Clocks where
  pack : Nat
  acquire : Nat
  mark : Nat
  send : Nat
  land : Nat
  inspect : Nat
  copy : Nat
  wait : Nat
  publish : Nat
  read : Nat
  finish : Nat
  deriving DecidableEq, Repr

def Clocks.positions (x : Clocks) := [x.pack,x.acquire,x.mark,x.send,x.land,x.inspect,
  x.copy,x.wait,x.publish,x.read,x.finish]

structure Line (v : Pair.Trace B) (d : D) (r : R) (n : Nat) (e : Item) (x : Clocks) : Prop where
  observed : Actual v d r n e
  token : Token B e.point.channel d e.source e.token e.ticket
  installation : Installation (v.channel e.point.channel) d e.source e.ticket e.token x.pack x.acquire x.mark
  installed : x.mark < x.send
  wire : WirePath (v.channel e.point.channel) d e.source e.ticket x.send x.land
  arrived : x.land < x.inspect
  action : x.copy = e.clock
  path : Path (v.channel e.point.channel) d r e.source e.ticket e.point.index
    x.inspect x.copy x.wait x.publish x.read x.finish
  ended : x.finish < n

theorem line (cold : v.state 0 = Pair.initial B) (h : Actual v d r n e) :
    ∃ x, Line v d r n e x := by
  obtain ⟨b,k,p,l,f,fn,last⟩ := h.lifetime cold
  have init : (v.channel e.point.channel).state 0 = World.initial (B.slice e.point.channel) :=
    congrFun cold _
  obtain ⟨send,land,lb,wire⟩ := last.transport init
  obtain ⟨t,pack,acq,mark,lt,install⟩ :=
    Native.Joint.ready init (CreditBridge.safe _ init (send+1)) wire.ready
  have eq := ticketUnique h.member install.token (h.locate.trans install.identity.symm)
  subst t
  have strict : mark < send := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with same|le
    · subst mark
      have bad := install.release.symm.trans wire.transmit
      contradiction
    · exact le
  exact ⟨⟨pack,acq,mark,send,land,b,e.clock,k,p,l,f⟩,h,Native.Joint.token h.member h.locate,
    install,strict,wire,lb,rfl,last,fn⟩

namespace Line
variable {x y : Clocks} (h : Line v d r n e x)
include h

theorem unique {m} (z : Line v d r m e y) : x = y := by
  obtain ⟨_,p,l,f⟩ := h.installation.unique z.installation
  obtain ⟨a,b⟩ := h.wire.unique z.wire
  obtain ⟨_,_,c,i,k,m,u,t⟩ := h.path.unique z.path
  cases x; cases y
  simp only [Clocks.mk.injEq]
  exact ⟨p,l,f,a,b,c,i,k,m,u,t⟩

theorem ordered : x.pack < x.acquire ∧ x.acquire < x.mark ∧ x.mark < x.send ∧
    x.send < x.land ∧ x.land < x.inspect ∧ x.inspect < x.copy ∧ x.copy < x.wait ∧
    x.wait < x.publish ∧ x.publish < x.read ∧ x.read < x.finish ∧ x.finish < n := by
  obtain ⟨a,b,c,i,j⟩ := h.path.order
  exact ⟨h.installation.order.1,h.installation.order.2,h.installed,h.wire.earlier,
    h.arrived,a,b,c,i,j,h.ended⟩

theorem chosen (i) (atClock : i ∈ x.positions) : Chosen v e.point.channel i := by
  obtain ⟨a,b,c⟩ := h.installation.chosenAt
  simp only [Clocks.positions,List.mem_cons,List.not_mem_nil,or_false] at atClock
  rcases atClock with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact Native.Joint.chosen h.wire.transmit (by intro eq; contradiction)
  · exact Native.Joint.chosen h.wire.arrive (by intro eq; contradiction)
  · exact Native.Joint.eventChosen h.path.inspect
  · exact Native.Joint.eventChosen h.path.copy.event
  · exact Native.Joint.eventChosen h.path.wait
  · exact Native.Joint.eventChosen h.path.releaseEvent
  · exact Native.Joint.chosen h.path.receive.site (by intro eq; contradiction)
  · exact Native.Joint.chosen h.path.finishSite (by intro eq; contradiction)

theorem permission (cold : v.state 0 = Pair.initial B) (wrapped : 4 ≤ e.ticket) :
    ∃ j g i w m, Native.Joint.Permitted B e.point.channel (v.channel e.point.channel)
      d e.source e.token x.pack j g i w m := by
  have order := h.ordered
  apply ((Native.Joint.safeAt v cold n).channels e.point.channel).pack x.pack
    (by omega) d e.source e.token h.installation.pack h.observed.member
  rw [h.observed.locate]
  exact wrapped
end Line

theorem integrated (cold : v.state 0 = Pair.initial B) (finish : v.Finished n) :
    Native.Joint.End v n ∧
    ∀ d r, Result v d r n ∧ ∀ e, Actual v d r n e →
      ∃ x, Line v d r n e x ∧ ∀ y, Line v d r n e y → y = x := by
  refine ⟨Native.Joint.atEnd cold finish,fun d r => ⟨terminal cold finish _ _,?_⟩⟩
  intro e h
  obtain ⟨x,hx⟩ := line cold h
  exact ⟨x,hx,fun _ hy => hy.unique hx⟩

#assert_proof_axioms Line.permission
#assert_proof_axioms Line.chosen
#assert_proof_axioms integrated
end Q1.Progress.Output
