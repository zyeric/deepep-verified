import BInstall
import BWire

/-! An unchosen projection is an idle transition, not a free source of
successful steps. Name global choices and the unchanged peer at all sites. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t z b e f N : Nat}

theorem beforeSubmit (cold : u.state 0 = World.initial a) (seq : Sequence u d s r q j p l b e z) :
    ∃ t x y f, f < p ∧ Installation u d s q t x y f := by
  have off : ∀ s' t', (u.offer p).site ≠ .mark s' t' d := by
    intro s' t'
    change u.site p ≠ _
    simp [seq.submit]
  have eq : (u.state (p+1)).ready d s = (u.state p).ready d s :=
    congrArg (fun lane : Lane => lane.board.ready)
      ((frame (u.reached p) (u.step p)).destination off s)
  have lt : q < ((u.state (p+1)).wire d s).sent :=
    Nat.lt_of_lt_of_eq seq.covers.2 seq.endpoint.2.symm
  have high := Nat.lt_of_lt_of_le lt ((u.valid (p+1)).links d s).submitted
  exact ready cold (CreditBridge.safe u cold p) (Nat.lt_of_lt_of_eq high eq)

variable {B : Launch} {v : Pair.Trace B} {c : D}

structure Chosen (v : Pair.Trace B) (c : D) (i : Nat) : Prop where
  select : (v.offer i).channel = c
  action : (v.offer i).offer = (v.channel c).offer i
  active : (v.offer i).offer.site ≠ .idle
  actual : World.tick (B.slice c) (v.offer i).offer (v.state i c) = some (v.state (i+1) c)
  others : ∀ e, e ≠ c → v.state (i+1) e = v.state i e

theorem chosen {op : Site} (site : (v.channel c).site i = op) (ne : op ≠ .idle) : Chosen v c i := by
  obtain ⟨sel,act⟩ := Extra.selected v site ne
  have eq : (v.offer i).offer = (v.channel c).offer i := by
    change _ = (v.offer i).atChannel c
    simp [Choice.atChannel,sel]
  refine ⟨sel,eq,by rw [act]; exact ne,?_,?_⟩
  · rw [eq]; exact (v.channel c).step i
  · exact fun e h => Pair.isolated (v.step i) e (fun same => h (same.symm.trans sel))

theorem eventChosen {ev : N9.ForwarderBatch.Event} (event : (v.channel c).event d r i = some ev) :
    Chosen v c i := by
  have active := (((v.channel c).logged d r i).mp (by rw [event]; rfl)).1
  apply chosen active
  unfold ownerSite
  split <;> intro eq <;> contradiction

theorem Ballot.chosenAt (out : Ballot (v.channel c) d s r q m j p l b e z k) :
    Chosen v c p ∧ Chosen v c l ∧ Chosen v c b ∧ Chosen v c e ∧ Chosen v c z ∧ Chosen v c k ∧
    (∀ a, Copies (v.channel c) d r s a q → Chosen v c a) := by
  have seq := out.path
  refine ⟨chosen seq.submit (by intro x; contradiction),chosen seq.post (by intro x; contradiction),
    eventChosen seq.inspect.2.2,?_,eventChosen seq.store,chosen out.vote.1 (by intro x; contradiction),?_⟩
  · rcases seq.route with ⟨_,_,skip⟩|⟨_,_,_,_,_,wait⟩
    · exact eventChosen skip.2.2
    · exact eventChosen wait.2.2
  · intro a copy
    obtain ⟨_,step⟩ := copy.2.2
    exact eventChosen step

theorem Installation.chosenAt (out : Installation (v.channel c) d s q t p l f) :
    Chosen v c p ∧ Chosen v c l ∧ Chosen v c f :=
  ⟨chosen (CreditBridge.packSite _ s out.pack).1 (by intro x; contradiction),
    chosen out.acquired.1 (by intro x; contradiction),chosen out.release (by intro x; contradiction)⟩

theorem Receipt.chosenAt {w : Nat} (out : Receipt (v.channel c) d s t n j i h w m) :
    Chosen v c j ∧ Chosen v c i ∧ Chosen v c h ∧ Chosen v c n :=
  ⟨chosen out.actual.cover.scan (by intro x; contradiction),
    chosen out.actual.cover.apply (by intro x; contradiction),
    chosen (op := .start s w) out.actual.asked.site (by intro x; contradiction),
    chosen (CreditBridge.packSite _ s out.actual.packed).1 (by intro x; contradiction)⟩

#assert_proof_axioms beforeSubmit
#assert_proof_axioms chosen
#assert_proof_axioms eventChosen
#assert_proof_axioms Ballot.chosenAt
#assert_proof_axioms Installation.chosenAt
#assert_proof_axioms Receipt.chosenAt
end Q1.Progress.Native.Joint
