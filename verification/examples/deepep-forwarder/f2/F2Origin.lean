import F2History

namespace ForwardCredit
open CommVerify CommVerify.Readers
variable {n : Nat} {g : Spec n} {s t : State n} {op : Action n} {fs : List (Frame n)}
  {w : Warp} {q i : Nat}

theorem firstCross (run : Run g s fs) (P : State n → Prop)
    (empty : ¬ P (initial g)) (endState : P s) :
    ∃ j : Fin fs.length, ¬ P (fs.get j).before ∧ P (fs.get j).after := by
  induction run with
  | initial => contradiction
  | @append a b ys x _ _ ih =>
    by_cases earlier : P a
    · obtain ⟨j,atJ⟩ := ih earlier
      refine ⟨⟨j.val,by simp;omega⟩,?_⟩
      simpa [List.get_eq_getElem,List.getElem_append_left j.isLt] using atJ
    · exact ⟨⟨ys.length,by simp⟩,by simpa using And.intro earlier endState⟩

theorem timeAt (run : Run g s fs) (j : Fin fs.length) :
    (fs.get j).before.now = j.val := by
  rw [length (run.before_at j), List.length_take,Nat.min_eq_left (Nat.le_of_lt j.isLt)]

private theorem observed {p : Sample} (edge : Step g s op t)
    (changed : s.cache w ≠ p) (after : t.cache w = p) :
    op = .observe w p.payment ∧ p.readAt = some s.now ∧ p.payment ∈ s.arrivals := by
  cases edge with
  | @observe j pay orig =>
    by_cases same : w = j
    · subst j
      simp only [Completion.bind_same] at after
      subst p
      exact ⟨rfl,rfl,orig⟩
    exact False.elim (changed (by simpa [same] using after))
  | _ => exact False.elim (changed after)

private theorem applied {p : Payment} {ys : List (Frame n)} (valid : Valid g) (run : Run g s ys)
    (edge : Step g s op t)
    (changed : p ∉ s.arrivals) (after : p ∈ t.arrivals) :
    ∃ x, op = .applyCredit x ∧ x ∈ s.book.issues ∧
      p.appliedAt = some s.now ∧ p.amount = x.post.head := by
  cases edge with
  | @applyCredit x sent fifo =>
    rcases List.mem_cons.mp after with rfl|old
    · refine ⟨x,rfl,sent,rfl,?_⟩
      change s.applied + (x.post.head - x.pre.head) = x.post.head
      have := ((History.valid valid.positive (history valid run)).saved x sent).advances
      omega
    · contradiction
  | _ => exact False.elim (changed after)

private theorem created {x : History.Issue n} (edge : Step g s op t)
    (changed : x ∉ s.book.issues) (after : x ∈ t.book.issues) :
    op = .coord .close ∧ x.sent = s.now ∧ x.done = s.book.done ∧
    x.pre = s.book.cell ∧ x.post = t.book.cell := by
  cases edge with
  | @reader r _ u _ _ =>
    simp only [State.forward] at after
    cases d : delta (s.atRow g r) (view g.key.source u) <;>
      rw [d] at after <;> exact False.elim (changed after)
  | @coord p book scan =>
    cases p <;> simp only [Scan,Poll.action,History.tick] at scan
    all_goals
      split at scan
      · obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp scan
        first
        | exact False.elim (changed after)
        | simp only at after
          split at after
          · rcases List.mem_cons.mp after with rfl|old
            · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
            · contradiction
          · contradiction
      · contradiction
  | _ => exact False.elim (changed after)

private theorem payments {x : History.Issue n} (run : Run g s fs) (mem : x ∈ s.book.issues) :
    ∃ a : Fin fs.length, (fs.get a).action = .coord .close ∧ x.sent = a.val ∧
      x.done = (fs.get a).before.book.done ∧ x.pre = (fs.get a).before.book.cell ∧
      x.post = (fs.get a).after.book.cell := by
  obtain ⟨a,lo,hi⟩ := firstCross run (fun t => x ∈ t.book.issues) (by simp [initial]) mem
  obtain ⟨op,atTime,others⟩ := created (run.edge_at a) lo hi
  exact ⟨a,op,atTime.trans (timeAt run a),others⟩

private theorem contained {P : Frame n → Prop} (j : Fin fs.length)
    (h : ∃ a : Fin (fs.take j.val).length, P ((fs.take j.val).get a)) :
    ∃ a : Fin fs.length, a.val < j.val ∧ P (fs.get a) := by
  obtain ⟨a,h⟩ := h
  have lt : a.val < j.val := Nat.lt_of_lt_of_le a.isLt (by simp)
  exact ⟨⟨a.val,Nat.lt_trans lt j.isLt⟩,lt,by simpa [List.get_eq_getElem] using h⟩

/-- One source of credit shared by all readers and all old tickets.
The observation may predate several later installations. -/
structure Origin (g : Spec n) (fs : List (Frame n)) (w : Warp) (sample : Sample)
    (x : History.Issue n) (a b c : Fin fs.length) : Prop where
  ordered : a.val < b.val ∧ b.val < c.val
  commit : (fs.get a).action = .coord .close
  stamp : x.sent = a.val
  done : x.done = (fs.get a).before.book.done
  pre : x.pre = (fs.get a).before.book.cell
  post : x.post = (fs.get a).after.book.cell
  applied : (fs.get b).action = .applyCredit x
  fromIssue : x ∈ (fs.get b).before.book.issues
  amount : sample.payment.amount = x.post.head
  arrival : sample.payment.appliedAt = some b.val
  read : (fs.get c).action = .observe w sample.payment
  cached : sample.readAt = some c.val
  required : ∀ q, q < x.post.head → Finished g (fs.take a.val) q

theorem origin (valid : Valid g) (run : Run g s fs) (nonzero : 0 < s.observed w) :
    ∃ x a b c, Origin g fs w (s.cache w) x a b c := by
  have init : (initial g).cache w ≠ s.cache w := by
    intro eq
    have := congrArg (fun r : Sample => r.payment.amount) eq
    exact Nat.ne_of_lt nonzero this
  obtain ⟨c,lo,hi⟩ := firstCross run (fun t => t.cache w = s.cache w) init rfl
  obtain ⟨read,whenRead,mem⟩ := observed (run.edge_at c) lo hi
  have wasNew : (s.cache w).payment ∉ (initial g).arrivals := by
    intro inside
    have eq := List.mem_singleton.mp inside
    exact Nat.ne_of_lt nonzero (congrArg Payment.amount eq.symm)
  obtain ⟨b,bc,notYet,here⟩ := contained
    (P:=fun a => (s.cache w).payment ∉ a.before.arrivals ∧ (s.cache w).payment ∈ a.after.arrivals) c
    (firstCross (run.before_at c) (fun u => (s.cache w).payment ∈ u.arrivals) wasNew mem)
  have paid := run.before_at b
  obtain ⟨x,applyCredit,sent,whenApplied,amt⟩ := applied valid paid (run.edge_at b) notYet here
  obtain ⟨j,close,stamp,done,pre,post⟩ := payments paid sent
  have jb : j.val < b.val := Nat.lt_of_lt_of_le j.isLt (by simp)
  let a : Fin fs.length := ⟨j.val,Nat.lt_trans jb b.isLt⟩
  have eq : (fs.take b.val).get j = fs.get a := by simp [a,List.get_eq_getElem]
  rw [eq] at close done pre post
  refine ⟨x,a,b,c,⟨⟨jb,bc⟩,close,stamp,done,pre,post,applyCredit,sent,amt,
    whenApplied.trans (congrArg some (timeAt run b)),read,
    whenRead.trans (congrArg some (timeAt run c)),?_⟩⟩
  intro q lt r k need
  have before := run.before_at a
  have cert := (History.valid valid.positive (history valid paid)).saved x sent
  have sound := (cert.safe.coordinate valid.positive cert.update).1
  have bound := Nat.lt_of_lt_of_le lt (sound.headBound r)
  rw [done,((invariant valid before.reachable).aligned r).done] at bound
  exact rowBefore valid before bound k need

theorem admission (valid : Valid g) (run : Run g s fs) (write : Step g s (.land w i) t)
    (old : q < i) (slot : q % g.cap = i % g.cap) :
    ∃ x a b c, Origin g fs w (s.cache w) x a b c ∧ q < x.post.head ∧ Finished g (fs.take a.val) q := by
  have credit := (grant valid run write).retire old slot
  obtain ⟨x,a,b,c,source⟩ := origin valid run (Nat.lt_of_le_of_lt (Nat.zero_le _) credit.1)
  have enough := Nat.lt_of_lt_of_eq credit.1 source.amount
  exact ⟨x,a,b,c,source,enough,source.required q enough⟩

#assert_proof_axioms origin
#assert_proof_axioms admission
end ForwardCredit
