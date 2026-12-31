import ECReuseSerial
import O1Final

/-! A consumed row represents a store if *some* reader has consumed
that ticket from the same channel and source. It need not be the reader
checking its mask. Give the exact extra coverage condition for the
logical projection, plus a terminal bridge for arbitrary external maps. -/
namespace EveningC.Reuse
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Program)
open EveningC.SerialCut (program)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S} {n q t p : Nat} {f : F}
  {E A : Type} {P : Program E A Nat} {m : Direct.Map v d n E A} {z : Sites E}

def Represented (v : Pair.Trace B) (d : D) (n : Nat) (c : D) (s : S) (q : Nat) :=
  ∃ x : Direct.Row v d n, x.item.point.channel = c ∧ x.item.source = s ∧ x.item.ticket = q

/-- Terminal coverage needs neither a particular reader nor an output
identity premise. The launch keeps only nonempty destination masks. -/
theorem represented (cold : v.state 0 = Pair.initial B) (done : Done v n)
    (hit : t ∈ (B.slice c).tokens d s) (whereAt : (B.slice c).ticket d s t = q) :
    Represented v d n c s q := by
  have id : Native.Joint.Token B c d s t q := Native.Joint.token hit whereAt
  obtain ⟨r,on⟩ := nonemptyMask id.mask
  let u := v.channel c
  have lt : q < chose u d r s n := by
    rw [decidedAll u (done c),← whereAt]
    exact (B.slice c).ticket_lt hit
  have init : u.state 0 = World.initial (B.slice c) := congrFun cold c
  obtain ⟨i,hi,_,route⟩ := decision init lt
  rcases route with ⟨off,_⟩|⟨_,copy⟩
  · exact (Bool.false_ne_true (off.symm.trans ((id.route r).trans on))).elim
  have consumed : issued u d r i < taken u d r n := by
    have full : taken u d r n = (B.slice c).rows d r := ((done c).windows d r).2.1
    rw [full]
    exact Nat.lt_of_lt_of_le copy.output.2
      (Nat.le_trans (issuedMono u d r _ _ hi) (Forward.tail_bound ((u.sound n).endp d r).reached))
  exact ⟨⟨r,⟨⟨c,issued u d r i⟩,s,q,t,i⟩,⟨hit,whereAt,copy,consumed⟩⟩,rfl,rfl,rfl⟩

theorem rowClock (cold : v.state 0 = Pair.initial B) (x : Direct.Row v d n) :
    x.item.clock < n := by
  obtain ⟨_,row⟩ := line cold x.actual
  have time := row.ordered
  have eq := row.action
  omega

private theorem sameStore (m : Direct.Map v d n E A) (x : Direct.Row v d n)
    (slot : x.item.ticket%4 = q%4)
    (h : Represented v d n x.item.point.channel x.item.source q) (f : F) :
    ∃ y, Direct.cell y (.rdma f) = Direct.cell x (.rdma f) ∧
      landing m x.item.point.channel x.item.source q f = m.writer y (.rdma f) := by
  obtain ⟨y,channel,src,ticket⟩ := h
  refine ⟨y,?_,?_⟩
  · simp only [Direct.cell,channel,src,ticket,slot]
  · simp only [landing,Direct.Map.writer,Direct.cell,Direct.ticket,channel,src,ticket]

def Aligned (m : Direct.Map v d n E A) (z : Sites E) (f : F) :=
  ∀ x : Direct.Row v d n,
    z.load x.item.point.channel x.item.source x.r x.item.ticket .copy x.item.clock f =
      m.read x (.rdma f)

/-- The exact issue with extending a prefix is writer coverage. -/
theorem LandingLayout.plane (h : LandingLayout P m z)
    (cold : v.state 0 = Pair.initial B) (link : Aligned m z f)
    (representedAt : ∀ (x : Direct.Row v d n) q, x.item.ticket%4 = q%4 →
      P.access (landing m x.item.point.channel x.item.source q f) = .write →
      ∀ t p, Reserved v d n x.item.point.channel x.item.source q t p →
      Represented v d n x.item.point.channel x.item.source q) :
    Direct.Plane P m (.rdma f) := by
  have typed (x : Direct.Row v d n) := h.typed x.item.point.channel x.item.source x.r
    x.item.ticket .copy x.item.clock (.copy x.actual.action.event) (rowClock cold x) f (.inl rfl)
  refine ⟨fun x => ?_,fun x => (typed x).2.1,fun x => (typed x).2.2.1,fun x => ?_,
    fun x => (typed x).2.2.2.2,?_⟩
  · rw [← link x]
    exact (typed x).1
  · rw [← link x]
    exact (typed x).2.2.2.1
  intro x w wr addr
  rcases h.cover x.item.point.channel x.item.source x.item.ticket f w wr addr with
    initial|⟨q,t,p,actual,slot,rfl⟩
  · exact .inl initial
  exact .inr (sameStore m x slot (representedAt x _ slot wr t p actual) f)

theorem LandingLayout.terminal (h : LandingLayout P m z)
    (cold : v.state 0 = Pair.initial B) (done : Done v n) (link : Aligned m z f) :
    Direct.Plane P m (.rdma f) := by
  apply h.plane cold link
  intro x q _ _ _ _ actual
  exact represented cold done actual.member actual.ticket

namespace Projection

def Covered (v : Pair.Trace B) (d : D) (n : Nat) (f : F) :=
  ∀ (x : Direct.Row v d n) q, x.item.ticket%4 = q%4 →
    Used v d n x.item.point.channel x.item.source q f →
    Represented v d n x.item.point.channel x.item.source q

theorem planeIff (cold : v.state 0 = Pair.initial B) (n : Nat) (a : Direct.Bytes B d) (f : F) :
    Direct.Plane (program (schedule v n a)) (mapping v d n) (.rdma f) ↔ Covered v d n f := by
  constructor
  · intro plane x q slot used
    have addr : address (.put x.item.point.channel x.item.source q f) =
        Direct.cell x (.rdma f) := by rw [address,Direct.cell,slot]
    rcases plane.cover x (.put x.item.point.channel x.item.source q f) (writes used) addr with init|⟨y,_,eq⟩
    · exact init.elim
    change Op.put x.item.point.channel x.item.source q f =
      Op.put y.item.point.channel y.item.source y.item.ticket f at eq
    obtain ⟨channel,src,ticket,_⟩ := Op.put.inj eq
    exact ⟨y,channel.symm,src.symm,ticket.symm⟩
  intro cover
  apply (layout cold n a).plane cold (fun _ => rfl)
  intro x q slot active _ _ _
  change mode v d n (.put x.item.point.channel x.item.source q f) = .write at active
  rw [mode] at active
  split at active
  · rename_i used
    exact cover x q slot used
  · contradiction

theorem terminalPlane (cold : v.state 0 = Pair.initial B) (done : Done v n)
    (a : Direct.Bytes B d) (f : F) :
    Direct.Plane (program (schedule v n a)) (mapping v d n) (.rdma f) := by
  apply (planeIff cold n a f).mpr
  rintro x q _ ⟨_,_,_,act,inside,field⟩
  obtain ⟨_,_,pack,_⟩ := act.reservation cold field.request inside
  exact represented cold done pack.member pack.ticket

#assert_proof_axioms planeIff
#assert_proof_axioms terminalPlane
#print axioms terminalPlane
end Projection
#assert_proof_axioms represented
#assert_proof_axioms LandingLayout.plane
#assert_proof_axioms LandingLayout.terminal
end EveningC.Reuse
