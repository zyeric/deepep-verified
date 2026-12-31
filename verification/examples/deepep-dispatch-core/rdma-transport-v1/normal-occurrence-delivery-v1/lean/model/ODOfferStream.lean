import ODOfferOnline
import NWBook

/-! A sufficient raw sampling alphabet. Every nondefault value is a
literal zero at a scan site, so its acquisition floor is zero. All other
requests use their current value. The construction names a canonical book
only for this generated run. It makes no assertion about a different X. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Online
open Q1.Progress.Evening (AtRead Backed Origin)
open Q1.Progress.Evening.Interval (clip floorAt value zero)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def basic (o : Attempt) : Prop :=
  ∀ l, o.sample l = none ∨ (o.sample l = some 0 ∧ ∃ d, o.site = .scan d)

theorem basicAdjust {o : Attempt} (h : basic o) (x : World) : basic (adjust x o) := by
  intro l
  by_cases same : (adjust x o).sample l = o.sample l
  · rw [same]
    exact h l
  obtain ⟨d,site,_,_,_,_,paid⟩ := changes same
  exact .inr ⟨paid,d,site⟩

theorem basicProject {k : Choice} (raw : basic k.offer) (c : D) : basic (k.atChannel c) := by
  unfold Choice.atChannel
  split
  · exact raw
  exact fun _ => .inl rfl

theorem basicOrigin {a : Input} {u : Run a} {i : Nat} {w : Word} {l : L}
    (init : u.state 0 = World.initial a) (raw : basic (u.offer i))
    (ask : AtRead u i w l) : Origin u i w l := by
  rcases raw l with empty | ⟨z,d,site⟩
  · exact ⟨i,Nat.le_refl _,(World.latestLane _ _ (u.offer i) w l empty).symm⟩
  refine ⟨0,Nat.zero_le _,?_⟩
  have initial : w.value (u.cut 0) = 0 := by
    rw [Run.cut,init,zero]
  have atScan : u.site i = .scan d := site
  rw [initial,value ask,z,atScan]
  cases w <;> simp [clip,floorAt]

theorem backed (B : Launch) {seed : Nat → Choice} (raw : ∀ i, basic (seed i).offer)
    (n : Nat) : Backed (generate B seed) n := by
  intro c i _ w l ask
  apply basicOrigin (u := (generate B seed).channel c) rfl _ ask
  change basic ((issue (before B seed i) (seed i)).atChannel c)
  rw [project]
  exact basicAdjust (basicProject (raw i) c) _

theorem stream (B : Launch) {seed : Nat → Choice} (raw : ∀ i, basic (seed i).offer) :
    Poll.Stream (generate B seed) (Poll.book (generate B seed)) :=
  Poll.bookStream (backed B raw)

/-- No witness is needed to create proposals in the alphabet. Each scan
gets an arbitrary lane mask. Site order and channel selection stay free. -/
def propose (order : Nat → D × Site) (mask : Nat → L → Bool) (i : Nat) : Choice :=
  ⟨(order i).1,⟨(order i).2,fun l => match (order i).2 with
    | .scan _ => if mask i l then some 0 else none
    | _ => none⟩⟩

theorem proposalBasic (order : Nat → D × Site) (mask : Nat → L → Bool) (i : Nat) :
    basic (propose order mask i).offer := by
  intro l
  unfold propose
  cases (order i).2 <;> simp

theorem streamFromMask (B : Launch) (order : Nat → D × Site) (mask : Nat → L → Bool) :
    Poll.Stream (generate B (propose order mask)) (Poll.book (generate B (propose order mask))) :=
  stream B (proposalBasic order mask)

#assert_proof_axioms basicOrigin
#assert_proof_axioms backed
#assert_proof_axioms stream
#assert_proof_axioms streamFromMask
#print axioms streamFromMask

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Online
