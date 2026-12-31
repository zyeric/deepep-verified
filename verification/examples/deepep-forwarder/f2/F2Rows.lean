import F2Origin

namespace ForwardCredit
open CommVerify CommVerify.Readers
open N9.ForwarderBatch (Inputs Source Reader Owner ReportAddress RecordImage)

def Key.rank (k : Key) : N9.ForwarderBatch.Rank :=
  ⟨8*k.domain.val + k.device.val,by have := k.domain.isLt; have := k.device.isLt; omega⟩

def Key.report (k : Key) (r : Reader) : ReportAddress :=
  ⟨k.rank,2*k.channel.val,r,k.source⟩

/-- One allocation and one launch. The block-zero source recognizer
only binds channel zero. Other columns of a Q1 graph are handled via
the graph labels, not by renaming this block. -/
structure Rows (g : Spec 8) : Prop extends Valid g where
  channel : g.key.channel = 0
  rank : ∀ r, (g.lane r).owner.rank = g.key.rank
  row : ∀ r, (g.lane r).owner.reader = r
  image : ∀ r, (g.lane r).records g.key.source = (g.lane 0).records g.key.source
  tag : ∀ x ∈ (g.lane 0).records g.key.source, x.source = g.key.source

theorem Rows.address {g : Spec 8} (rows : Rows g) (r : Reader) :
    (g.lane r).owner.report g.key.source = g.key.report r := by
  simp [Owner.report,Owner.block,Key.report,rows.channel,rows.rank,rows.row]

theorem Rows.route {g : Spec 8} (rows : Rows g) (r : Reader) (q : Nat) :
    (g.lane r).routed g.key.source q =
      ((g.lane 0).mask g.key.source q).testBit r.val := by
  simp only [Inputs.routed, Inputs.mask, rows.row, rows.image r]

theorem Key.separate {k j : Key} {r u : Reader} (same : k.report r = j.report u) :
    k.domain = j.domain ∧ k.device = j.device ∧ k.channel = j.channel ∧
      k.source = j.source ∧ r = u := by
  simp only [report,rank,ReportAddress.mk.injEq,Fin.mk.injEq] at same
  obtain ⟨hRank,hChannel,hRow,hSource⟩ := same
  have := k.device.isLt
  have := j.device.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega),hSource,hRow⟩

/-- In-memory residue and an unbounded generation, within one logical
key. Counter overflow and reuse across allocations are outside this view. -/
def position {n : Nat} (g : Spec n) (q : Nat) := (g.key,q % g.cap,q / g.cap)

theorem ticketIdentity {n : Nat} {g : Spec n} {i j : Nat}
    (eq : position g i = position g j) : i = j := by
  obtain ⟨_,eq⟩ := Prod.mk.inj eq
  obtain ⟨slot,gen⟩ := Prod.mk.inj eq
  have a := Nat.mod_add_div i g.cap
  have b := Nat.mod_add_div j g.cap
  rw [slot,gen] at a
  exact a.symm.trans b

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {k : Nat} {op : Action n}

def toRow (r : Fin n) (a : Frame n) : Option N9.ForwarderBatch.Frame :=
  match a.action with
  | .reader j e => if j = r then some ⟨a.before.lane r,e,a.after.lane r⟩ else none
  | _ => none

theorem rowRun (run : Run g s fs) (j : Fin n) :
    N9.ForwarderBatch.Run (g.lane j) (s.lane j) (fs.filterMap (toRow j)) := by
  induction run with
  | initial => exact .initial
  | @append a b ys x _ edge ih =>
    rw [List.filterMap_append]
    cases edge with
    | @reader i e u step _ =>
      by_cases eq : i = j
      · subst i
        simpa [toRow,State.forward] using ih.append step
      · simpa [toRow,State.forward,eq,Ne.symm eq] using ih
    | _ => simpa [List.filterMap_cons,State.arrive,toRow] using ih

theorem retired (valid : Valid g) (run : Run g s fs) (yes : s.book.cell.retired r = true) :
    ∃ before prior, N9.ForwarderBatch.Run (g.lane r) before prior ∧
      fs.filterMap (toRow r) = prior ++ [⟨before,.retire (g.lane r).owner,s.lane r⟩] ∧
      ∀ src, before.remaining src = 0 ∧ before.rdmaHead src = (g.lane r).total src ∧
        N9.ForwarderBatch.latestBatchReport prior ((g.lane r).owner.report src) =
          (if (g.lane r).total src = 0 then none else some ((g.lane r).total src)) ∧
        (s.lane r).reportValue src = (g.lane r).total src := by
  have inv := invariant valid run.reachable
  have bit := ((inv.aligned r).retired.trans (fields _ _).2.1).symm.trans yes
  exact (N9.ForwarderBatch.retirement_cut (rowRun run r) (valid.well r)
    ((N9.ForwarderBatch.reached_invariant (inv.localRun r)).retired.mp bit)).2

#assert_proof_axioms Rows.address
#assert_proof_axioms Rows.route
#assert_proof_axioms Key.separate
#assert_proof_axioms ticketIdentity
#assert_proof_axioms rowRun
#assert_proof_axioms retired
end ForwardCredit
