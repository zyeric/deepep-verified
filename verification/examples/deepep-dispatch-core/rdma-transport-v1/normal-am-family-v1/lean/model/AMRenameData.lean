import AMRename

/-! All static schedule data, including the designated source and
write value, survives the change of posting. A common retiming on
both carriers also preserves the entire clock and all cuts. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
open _root_.W2.Stream (Posting Event Issue label uniqueLabel byCut)
open Entrance Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {p q : Posting v} {i i' : Event p} {j j' : Event q}

namespace Rel
variable (a : Rel p q i j) (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes cold q
include a done

theorem data :
    (old).access i = (new).access j ∧ (old).addr i = (new).addr j ∧
    (old).value i = (new).value j ∧ Rel p q ((old).fromWrite i) ((new).fromWrite j) ∧
    ∀ t, (raw u.bytes cold p t).time i = (raw u.bytes cold q t).time j := by
  have same := sameSent cold done p q
  rcases q with ⟨sent,s,lo,hi⟩
  change p.sent = sent at same
  subst sent
  have eq : i = j := uniqueLabel p i j a
  subst j
  exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem access : (old).access i = (new).access j := (a.data u cold done).1

theorem location : (old).addr i = (new).addr j := (a.data u cold done).2.1

theorem payload : (old).value i = (new).value j := (a.data u cold done).2.2.1

theorem source : Rel p q ((old).fromWrite i) ((new).fromWrite j) :=
  (a.data u cold done).2.2.2.1

theorem active : _root_.W2.Stream.active old i ↔ _root_.W2.Stream.active new j := by
  unfold _root_.W2.Stream.active
  rw [a.access u cold done]

theorem clock (t : Issue v → Nat) :
    (raw u.bytes cold p t).time i = (raw u.bytes cold q t).time j :=
  (a.data u cold done).2.2.2.2 t

theorem rank (t : Issue v → Nat) :
    stamp (raw u.bytes cold p t) i = stamp (raw u.bytes cold q t) j := by
  unfold stamp
  rw [a.clock u cold done t]

theorem inside (t : Issue v → Nat) (k : Nat) :
    byCut (raw u.bytes cold p t) k i ↔ byCut (raw u.bytes cold q t) k j := by
  constructor
  · rintro ⟨live,lt⟩
    exact ⟨(a.active u cold done).mp live,by rw [← a.clock u cold done t]; exact lt⟩
  rintro ⟨live,lt⟩
  exact ⟨(a.active u cold done).mpr live,by rw [a.clock u cold done t]; exact lt⟩

#assert_proof_axioms data
#assert_proof_axioms access
#assert_proof_axioms location
#assert_proof_axioms payload
#assert_proof_axioms source
#assert_proof_axioms active
#assert_proof_axioms clock
#assert_proof_axioms rank
#assert_proof_axioms inside
#print axioms data
#print axioms inside
end Rel

theorem activeTotal (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (done : v.Finished n) (q : Posting v) (i : Event p)
    (live : _root_.W2.Stream.active (_root_.W2.Stream.trace u.bytes cold p) i) :
    ∃ j : Event q, Rel p q i j ∧ _root_.W2.Stream.active (_root_.W2.Stream.trace u.bytes cold q) j ∧
      ∀ k : Event q, Rel p q i k → k = j := by
  obtain ⟨j,a⟩ := total cold done q i
  exact ⟨j,a,(a.active u cold done).mp live,fun _ b => b.only a⟩

#assert_proof_axioms activeTotal
end Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
