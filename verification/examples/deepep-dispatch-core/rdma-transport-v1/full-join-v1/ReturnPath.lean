import ForwardSites
import ReadyChain

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
open CommVerify.EventGraph Prehead

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {m : Group} {xs : List Entry}

-- One field or byte, in one source/destination/channel. Local copies
-- overwrite the receive slot in the packing warp. Peer stores are made by
-- another warp after release through the sender's transaction bitmap.
inductive Endpoint (p : Program E A Nat) (e : Execution E Nat)
    (poll store : E) (j : Nat) : Prop where
  | localWrite (arrive depart : E)
    (fromPoll : p.programOrder poll arrive)
    (at523 : arrive = depart ∨ e.cause arrive depart)
    (byWriter : p.programOrder depart store)
    (write : p.access store = .write)
  | peerWrite (ready : E) (packed : p.programOrder poll ready)
    (relay : Staged p e ready store j)

theorem Endpoint.follows {poll store : E} {j : Nat} (h : Consistent p e)
    (path : Endpoint p e poll store j) : e.cause poll store ∧ p.access store = .write := by
  cases path with
  | localWrite a b left sync right wr =>
    refine ⟨h.causeTrans (h.programOrderCausal left) ?_,wr⟩
    rcases sync with rfl | step
    · exact h.programOrderCausal right
    · exact h.causeTrans step (h.programOrderCausal right)
  | peerWrite ready prior relay =>
    obtain ⟨_,_,wr,_⟩ := relay.byteSite
    exact ⟨h.causeTrans (h.programOrderCausal prior) (relay.ordered h),wr⟩

-- The peer adapter projects each 64-bit red.release.sys as a write
-- of the resulting total. No counter wrap and no NIC/mixed-width writes.
-- A positive cached value identifies the acquire which populated the
-- register, not necessarily a load in the current loop iteration.
structure Return (m : Group) (xs : List Entry) (p : Program E A Nat) (e : Execution E Nat) where
  credit : A
  issue : Nat → E
  replace : Nat → E
  writers : ∀ w, p.access w = .write → p.address w = credit →
    p.writeValue w = 0 ∨ ∃ x ∈ xs, w = issue x.2.1 ∧ p.writeValue w = x.2.1
  released : ∀ x ∈ xs, p.release (issue x.2.1)
  poll : Nat → E
  sampled : ∀ a (j : Fin (m.rows a).length), (m.rows a)[j].head ≠ 0 →
    p.access (poll j.val) = .read ∧ p.address (poll j.val) = credit ∧
    p.acquire (poll j.val) ∧ e.readValue (poll j.val) % 4294967296 = (m.rows a)[j].head ∧
    Endpoint p e (poll j.val) (replace j.val) j.val
  system : ∀ x ∈ xs, ∀ j, p.scopeCompatible (issue x.2.1) (poll j)

namespace Return
variable (t : Return m xs p e)

theorem link (h : Consistent p e) (bounded : ∀ x ∈ xs, 0 < x.2.1 ∧ x.2.1 < 2147483648)
    (x : Entry) (hx : x ∈ xs) (a : Peer) (j : Fin (m.rows a).length)
    (sample : (m.rows a)[j].head = x.2.1) :
    e.cause (t.issue x.2.1) (t.replace j.val) ∧ p.access (t.replace j.val) = .write := by
  have pos := (bounded x hx).1
  obtain ⟨read,cell,acq,val,route⟩ := t.sampled a j (by omega)
  rw [sample,h.valueAgreement read] at val
  rcases t.writers _ (h.rfIsWrite read) ((h.rfSameAddress read).trans cell) with
    zero | ⟨y,hy,src,total⟩
  · rw [zero,Nat.zero_mod] at val; omega
  rw [total,Nat.mod_eq_of_lt (Nat.lt_trans (bounded y hy).2 (by decide))] at val
  rw [val] at src
  have rel := t.released x hx
  have scope := t.system x hx j.val
  rw [← src] at rel scope
  have sync := h.directSyncCausal read rel acq scope
  rw [src] at sync
  obtain ⟨edge,wr⟩ := route.follows h
  exact ⟨h.causeTrans sync edge,wr⟩

end Return

#assert_proof_axioms Endpoint.follows
#assert_proof_axioms Return.link
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
