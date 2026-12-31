import AMLandingWriters

/-! The slot residue locates a cell. The initial active writer
has ticket less than four, and consecutive active writers differ
by exactly four. Reuse guarantees every intervening reservation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Open.Landing (Ever)
open _root_.W2.Stream (Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {d c : D} {s : S} {q k : Nat} {f : F}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem landingCollision (loc : (sch).addr (reservedWord p d c s q f) =
    (sch).addr (reservedWord p d c s k f)) : q%4 = k%4 := by
  have eq : (d,Direct.Cell.rdma c s (q%4) f) =
      (d,Direct.Cell.rdma c s (k%4) f) := Sum.inl.inj loc
  exact (Direct.Cell.rdma.inj (Prod.mk.inj eq).2).2.2.1

theorem initialLanding (old : Ever v d c s q) (g : F) :
    ¬ HasEarlier sch (reservedWord p d c s q g) ↔ q < 4 := by
  constructor
  · intro init
    apply Nat.lt_of_not_ge
    intro high
    have slot : (q-4)%4 = q%4 := by omega
    obtain ⟨paid,step,_⟩ := earlierLanding u cold p old (by omega : q-4 < q) slot g
    exact init ⟨reservedWord p d c s (q-4) g,(landingWrite u cold p).mpr paid,
      landingPlace u cold p d c s g slot,step⟩
  rintro small ⟨w,wr,loc,early⟩
  obtain ⟨t,paid,slot,rfl⟩ := landingWriter u cold p wr loc.symm
  have less := (landingIndex u cold p paid old slot.symm g).mp early
  omega

theorem nextLanding (d c : D) (s : S) (q k : Nat) (g : F) :
    NextWriter sch (reservedWord p d c s q g) (reservedWord p d c s k g) ↔
      k = q + 4 ∧ Ever v d c s k := by
  constructor
  · intro h
    have old : Ever v d c s q := (landingWrite u cold p (f := g)).mp h.first
    have new : Ever v d c s k := (landingWrite u cold p (f := g)).mp h.last
    have slot := landingCollision u cold p h.same
    have lt := (landingIndex u cold p old new slot g).mp h.time
    refine ⟨?_,new⟩
    by_cases eq : k = q+4
    · exact eq
    have later : q+4 < k := by omega
    have same : q%4 = (q+4)%4 := by omega
    obtain ⟨middle,hi,_⟩ :=
      earlierLanding u cold p new later (same.symm.trans slot) g
    have lo := (earlierLanding u cold p middle (by omega : q < q+4) same g).2.1
    exact (h.adjacent ⟨reservedWord p d c s (q+4) g,(landingWrite u cold p).mpr middle,
      landingPlace u cold p d c s g same,lo,hi⟩).elim
  rintro ⟨eq,new⟩
  have slot : q%4 = k%4 := by omega
  obtain ⟨old,time,_⟩ := earlierLanding u cold p new (by omega : q < k) slot g
  refine ⟨(landingWrite u cold p).mpr old,(landingWrite u cold p).mpr new,
    landingPlace u cold p d c s g slot,time,?_⟩
  rintro ⟨w,wr,loc,left,right⟩
  obtain ⟨t,paid,residue,rfl⟩ := landingWriter u cold p wr loc
  have lo := (landingIndex u cold p old paid residue g).mp left
  have hi := (landingIndex u cold p paid new (residue.symm.trans slot) g).mp right
  omega

#assert_proof_axioms landingCollision
#assert_proof_axioms initialLanding
#assert_proof_axioms nextLanding
#print axioms initialLanding
#print axioms nextLanding
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
