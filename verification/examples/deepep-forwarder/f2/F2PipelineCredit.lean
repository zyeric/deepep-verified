import F2Pipeline

/-! Use the two grants on a single finite stream of global steps. -/
namespace ForwardCredit.Pipeline
open CommVerify
open N9.ForwarderBatch (Source)

variable {n : Nat} {d : Joint.Link n} {p : Policies n} {s t : Model n} {a : Op n}
  {fs : List (Record n)} {r : Fin n} {q i h : Nat} {src : Source} {w : Warp}

theorem landing (valid : Valid d p) (run : Prefix d p s fs) (edge : Act d p s a t)
    (write : joint a src = .land w i) (old : q < i) (slot : q % d.cap = i % d.cap) :
    let xs := (fs.map toJoint).map (Joint.takeColumn src)
    ∃ x l m j, Origin (d.column src) xs w ((s.input src).cache w) x l m j ∧
      q < x.post.head ∧ x.pre.head + d.chunk ≤ x.post.head ∧
      ∀ r, ∃ k b, Vote (d.column src) (xs.take l.val) r x.post.head k b :=
  Joint.paid valid.1 (project run).1 (forward edge) write old slot

private theorem source {u : Op n} (load : localOp r u = .upstream (.reader r (.readNvlHead h))) :
    ∃ a, u = .senders a ∧ a 0 = .reader r (.readNvlHead h) := by
  cases u with
  | senders a => exact ⟨a,rfl,Peer.Role.upstream.inj load⟩
  | receive => simp only [localOp] at load; split at load <;> simp at load

private theorem target {u : Op n} (got : localOp r u = .receive h) : u = .receive r h := by
  cases u with
  | senders => contradiction
  | receive =>
    simp only [localOp] at got
    split at got
    · rename_i eq
      rw [eq,Peer.Role.receive.inj got]
    contradiction

/-- An actual receive is the only step that changes done. -/
private theorem monotone (edge : Act d p s a t) (r : Fin n) :
    (s.output r).done ≤ (t.output r).done := by
  cases edge with
  | senders => exact Nat.le_of_eq (Peer.unchanged _ _ _ _).1.symm
  | @receive j k positive _ =>
    by_cases same : r = j
    · subst j
      simp only [reply,Completion.bind_same,N9.Batching.pull]
      split <;> exact Nat.le_of_lt positive
    simp [reply,same]

private theorem doneAfter (run : Prefix d p s fs) (r : Fin n) (l : Fin fs.length) :
    ((fs.get l).after.output r).done ≤ (s.output r).done := by
  induction run with
  | initial => exact Fin.elim0 l
  | @append a b xs op prior edge ih =>
    by_cases lt : l.val < xs.length
    · simpa [List.get_eq_getElem,List.getElem_append_left lt] using
        Nat.le_trans (ih ⟨l.val,lt⟩) (monotone edge r)
    have hi := l.isLt
    simp at hi
    have eq : l.val = xs.length := by omega
    simp [List.get_eq_getElem,eq]

private theorem covered (valid : Valid d p) (run : Prefix d p s fs)
    {b l : Fin fs.length} (newRow : ((fs.get b).before.output r).done ≤ q)
    (funds : q < ((fs.get l).after.output r).head) : b.val ≤ l.val := by
  apply Nat.le_of_not_gt
  intro lt
  have paid := (((safety valid ((run.before_at l).append (run.edge_at l))).2 r).1).returned
  have inner : l.val < (fs.take b.val).length := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt b.isLt)]
    exact lt
  have later : ((fs.get l).after.output r).done ≤ ((fs.get b).before.output r).done := by
    simpa [List.get_eq_getElem] using doneAfter (run.before_at b) r ⟨l.val,inner⟩
  exact Nat.not_lt_of_ge newRow (Nat.lt_of_lt_of_le funds (Nat.le_trans paid later))

def Receipt (p : Policies n) (fs : List (Record n)) (r : Fin n) (h q : Nat) :=
  ∃ j l b : Fin fs.length, ∃ a k m,
    l.val < j.val ∧ b.val ≤ l.val ∧
    (fs.get j).action = .senders a ∧ a 0 = .reader r (.readNvlHead h) ∧
    h ≤ ((fs.get j).before.output r).head ∧
    (fs.get l).action = .receive r k ∧ q < k ∧
    (p r).notify ((fs.get l).before.output r).head k = true ∧
    ((fs.get l).after.output r).head = k ∧
    (fs.get b).action = .receive r m ∧
    ((fs.get b).before.output r).done ≤ q ∧ q < m ∧ m ≤ ((fs.get b).before.output r).tail

private theorem origin (valid : Valid d p) (run : Prefix d p s fs)
    (paid : Peer.Released r (p r) (fs.map (toPair r)) h q) :
    Receipt p fs r h q := by
  obtain ⟨j,load,upto,⟨b,m,got,lo,hi,limit⟩,l,lt,k,notify,upper,fired,after⟩ := paid
  have shrink (u : Fin (fs.map (toPair r)).length) : u.val < fs.length := by
    simpa using u.isLt
  have small : b.val < j.val := Nat.lt_of_lt_of_le b.isLt (by rw [List.length_take]; exact Nat.min_le_left _ _)
  let x : Fin fs.length := ⟨j.val,shrink j⟩
  let y : Fin fs.length := ⟨l.val,shrink l⟩
  let z : Fin fs.length := ⟨b.val,Nat.lt_trans small (shrink j)⟩
  have first : (fs.map (toPair r)).get j = toPair r (fs.get x) := by
    simp [x,List.get_eq_getElem]
  have second : (fs.map (toPair r)).get l = toPair r (fs.get y) := by
    simp [y,List.get_eq_getElem]
  have third : ((fs.map (toPair r)).take j.val).get b = toPair r (fs.get z) := by
    simp [z,List.get_eq_getElem]
  rw [first] at load upto
  rw [second] at notify fired after
  rw [third] at got lo limit
  obtain ⟨a,act,read⟩ := source (u:=(fs.get x).action) load
  have order : z.val ≤ y.val := covered valid run (r:=r) (b:=z) (l:=y) lo
    (Nat.lt_of_lt_of_eq upper after.symm)
  exact ⟨x,y,z,a,k,m,lt,order,act,read,upto,target notify,upper,fired,after,target got,lo,hi,limit⟩

theorem peer (valid : Valid d p) (run : Prefix d p s fs) (edge : Act d p s a t)
    {slot : Nat} (copy : localOp r a = .upstream (.reader r (.copyToNvl src i slot))) :
    let lane := (s.input 0).lane r
    slot = lane.nvlTail % 4 ∧ RingProtocol.Grant 4 lane.nvlTail lane.nvlHead
      (Receipt p fs r lane.nvlHead) := by
  obtain ⟨physical,_,funds⟩ := grant valid run edge copy
  exact ⟨physical,funds.room,fun _ lo hi => origin valid run (funds.release _ lo hi)⟩

/-- Stopping a column witnesses retirement of every actual row. It
does not require all peer rows to have been consumed, nor final RDMA
credit to be refunded. -/
theorem stopped (valid : Valid d p) (run : Prefix d p s fs)
    (stop : (s.input src).book.cell.stopped = true) :
    (∀ r, (s.output r).tail = Nvl.rows (d.lane r)) ∧
    ∀ c, let a := port (d.column c) (s.input c)
      a.published = a.total ∧ a.sent = a.total ∧ a.ready = a.total ∧
      ∀ r, a.retired r = true ∧ a.report r = a.total ∧ a.complete r = a.total := by
  obtain ⟨cols,rows⟩ := safety valid run
  have ended (r : Fin n) (c : Source) : ((s.input c).lane r).retiredBit = true := by
    have yes : ((s.input src).lane r).retiredBit = true := (cols src).1.exited stop r
    have synced := (Joint.project (project run).1).1
    rw [synced src] at yes
    rw [synced c]
    exact yes
  refine ⟨fun r => ((rows r).2.2.2.2.2.2.2 (ended r 0)).1,?_⟩
  intro c a
  have fact : a.Safe d.cap := (cols c).1
  let r : Fin n := ⟨0,(valid.1 c).readers⟩
  have done := (fact.retired r (ended r c)).2
  obtain ⟨lo,mid,high⟩ := fact.order
  have lower := (fact.rows r).2.2
  exact ⟨by omega,by omega,by omega,fun i => ⟨ended i c,fact.retired i (ended i c)⟩⟩

#assert_proof_axioms landing
#assert_proof_axioms peer
#assert_proof_axioms stopped
end ForwardCredit.Pipeline
