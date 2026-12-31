import W2POFrame
import W2POSingle

/-! Even a minimum cross-component extension retains every original B
cause. On the concrete run a later ingress observation comes after the
earlier finish, while B already orders that observation before the old
output. The explicit calendar premise gives emit an upper deadline. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Ingress
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family inversion)
set_option maxRecDepth 32768
set_option maxHeartbeats 4400000

def Clash (g : Graph) (i j : g.E) (actual deadline : Nat) :=
  deadline < actual ∧ g.x.cause i j ∧
  ∀ mark : g.E → Nat → Prop, mark i actual →
    ∀ t, t ≤ deadline → mark j t → ¬ ∃ seen, Family g.p g.x mark seen

theorem clash {g : Graph} {i j : g.E} {actual deadline : Nat}
    (late : deadline < actual) (edge : g.x.cause i j) : Clash g i j actual deadline :=
  ⟨late,edge,fun _ ma _ lt mb => inversion g.ok ma mb (Nat.lt_of_le_of_lt lt late) edge⟩

theorem retained {g a : Graph} {b : Boundary g} (r : Trim (b.order a)) (s : Schedule r.graph)
    {i j : g.E} {actual deadline : Nat} (c : Clash g i j actual deadline) :
    Clash s.graph (Collate.device g a i) (Collate.device g a j) actual deadline :=
  clash c.1 (.keep (.inr (.both c.2.1)))

variable {n : Nat} {g : Graph} (b : Boundary g)
    (z : DeviceView Wrap.v n Wrap.input g)
    (a : Source Wrap.v n Wrap.input)

def Conflict :=
  ∀ c d : D, ∃ x y : Direct.Row Wrap.v d n, ∃ old later : Clocks,
    x.r = 7 ∧ x.item.point.channel = c ∧ x.item.point.index = 5 ∧
    y.r = 7 ∧ y.item.point.channel = c ∧ y.item.point.index = 9 ∧
    Line Wrap.v d x.r n x.item old ∧ Line Wrap.v d y.r n y.item later ∧
    old.finish < later.copy ∧
    ∃ j, (z.port d).Evidence y j later ∧
      ∀ byte f, let src := (z.port d).capture.ingress j byte
                let dst := (Stack.output z d).writer x (.output f)
                let tm := ((z.port d).capture.network j.1).clock.atHit y.r j.2 byte
                Clash g src dst tm old.finish ∧
                ∀ r : Trim (b.order a.g), ∀ s : Schedule r.graph,
                  Clash s.graph (Collate.device g a.g src) (Collate.device g a.g dst)
                    tm old.finish

variable (h : Q1.Progress.Evening.Provider Wrap.v n) (done : Wrap.v.Finished n)
    (proof : Wrap.Witness h done a)

include proof in
theorem across (levels : Frame.Levels b z) (high : Late b z) : Conflict b z a := by
  intro c d
  obtain ⟨s,e,w,col,nine,uses,_⟩ := proof.2.2 c d
  let y : Direct.Row Wrap.v d n := ⟨7,e,col.actual⟩
  obtain ⟨x,i,lx,rx,cx,five,_,lt,_⟩ := uses.2.2
  obtain ⟨j,t,ev,_⟩ := (z.port d).each h.cold done.complete y
  have eq : t = w := ev.controls.line.unique col.line
  subst t
  refine ⟨x,y,i,w,rx,cx,five,rfl,col.channel,nine,lx,col.line,lt,j,ev,?_⟩
  intro byte f
  have low := (levels d y.r j byte f).1
  have hi := high d x f
  have edge : g.x.cause ((z.port d).capture.ingress j byte)
      ((Stack.output z d).writer x (.output f)) := b.full (by rw [low,hi]; decide)
  have fail := clash (Nat.lt_of_lt_of_le lt (ev.service byte).1) edge
  exact ⟨fail,fun r p => retained r p fail⟩

def AtWitness :=
  let plans := channels Wrap.input h done Wrap.fits
  let size := rings Wrap.input h done Wrap.fits
  let cut := atCut h.cold done
  let p := Ordered.gap plans (run plans) size (standard plans) (calls plans) cut
  let front := Original.withReaders plans (run plans) size (standard plans) (calls plans) cut
  Conflict p front a

include proof in
theorem onWitness : AtWitness a h done := by
  let plans := channels Wrap.input h done Wrap.fits
  let size := rings Wrap.input h done Wrap.fits
  let cut := atCut h.cold done
  let p := Ordered.gap plans (run plans) size (standard plans) (calls plans) cut
  let front := Original.withReaders plans (run plans) size (standard plans) (calls plans) cut
  have levels := Frame.levels_at plans (run plans) size (standard plans) (calls plans) cut
  have pre := Ordered.before plans (run plans) size (standard plans) (calls plans) cut a
  exact across p front a h done proof levels ((before_iff_late p front a.g a.m).mp pre)

theorem active :
    ∃ k, ∃ cut : Cut Wrap.v k, ∃ ready : Q1.Progress.Evening.Provider Wrap.v k,
    ∃ src : Source Wrap.v k Wrap.input,
      Wrap.Witness ready cut.done src ∧ Test ready cut.done src ∧ AtWitness src ready cut.done ∧
      ∃ q : Supplied Wrap.input Wrap.fits ready cut.done,
        Entrance.SameGraph Wrap.input Wrap.fits ready cut.done src q ∧
        Wrap.Confirmed q ∧ q.Indexed ∧ q.Public := by
  obtain ⟨k,cut,_,_,ready,src,wit,comp,client⟩ := W2PO.single
  exact ⟨k,cut,ready,src,wit,comp,onWitness src ready cut.done wit,client⟩

#assert_proof_axioms clash
#assert_proof_axioms retained
#assert_proof_axioms across
#assert_proof_axioms onWitness
#assert_proof_axioms active
#print axioms across
#print axioms active
end Q1.Progress.Output.Dispatch.W2PO.Ingress
