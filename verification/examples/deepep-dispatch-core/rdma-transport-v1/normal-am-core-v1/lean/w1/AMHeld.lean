import AMGates

/-! Agreement in the actual two restrictions. A missing device host
event stays outside the comparison, even if the logical result is known. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Consistent Execution Program)
open Direct (Stage cell)
open EveningC.SerialCut (program)
open EveningC (Read)
open _root_.W2.Stream (Posting Event Issue byCut)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem retain {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {s : E → Prop} {r w : E} {value : Nat}
    (ok : Consistent (maskP P s) (maskX X s)) (info : Read P X r w value)
    (live : s r) : Read (maskP P s) (maskX X s) r w value := by
  have rd := (_root_.W2.Mask.rd (P := P)).mpr ⟨live,info.read⟩
  have wr := ok.rfIsWrite rd
  have src : (maskX X s).readsFrom r = w := info.source
  rw [src] at wr
  exact EveningC.readOf ok rd ⟨(_root_.W2.Mask.wr.mp wr).1,live,info.earlier⟩ src info.loaded

variable {B : Launch} {v : Pair.Trace B} {d : D} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n} (z : Supplied u fit h done)
    {p : Posting v} (tick : Issue v → Nat)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    (a b : Visit v d n) (t : Stage)

local notation "mask" => byCut (raw u.bytes h.cold p tick) k
local notation "see" => W2.Full.prefixAt z k
local notation "prog" => ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R
local notation "accesses" => z.source.m d

theorem held (main : Endpoint z) (host : HostSource z)
    (g : Generates u h.cold p R) (ok : Consistent prog X)
    (bound : ∀ e : _root_.W2.Stream.Ended v, tick e.issue ≤ e.last)
    (live : see ((accesses).read a.row t)) :
    Read (maskP prog mask) (maskX X mask) (a.readAt p t) (a.writeAt p t) (a.word u t) ∧
    Read (maskP z.source.g.p see) (maskX z.source.g.x see)
      ((accesses).read a.row t) ((accesses).writer a.row t) (a.word u t) := by
  have old := common h.cold a t z.source g ok
  exact ⟨retain ((slices_iff u h.cold tick g ok).mpr bound k).valid old.1
    (((bothLive a p tick z main host t k).mp live).1),
    retain (main.data.timing.family.check k) old.2.1 live⟩

theorem heldPair (main : Endpoint z) (host : HostSource z)
    (g : Generates u h.cold p R) (ok : Consistent prog X)
    (bound : ∀ e : _root_.W2.Stream.Ended v, tick e.issue ≤ e.last)
    (loc : cell a.row t = cell b.row t)
    (l : see ((accesses).read a.row t)) (r : see ((accesses).read b.row t)) :
    Agreement (maskP prog mask) (maskX X mask)
      (maskP z.source.g.p see) (maskX z.source.g.x see)
      (a.readAt p t) (a.writeAt p t) (b.readAt p t) (b.writeAt p t)
      ((accesses).read a.row t) ((accesses).writer a.row t)
      ((accesses).read b.row t) ((accesses).writer b.row t) := by
  obtain ⟨x,y,_⟩ := (common h.cold a t z.source g ok).2.2 b loc
  obtain ⟨ll,dl⟩ := held z tick a t main host g ok bound l
  obtain ⟨lr,dr⟩ := held z tick b t main host g ok bound r
  exact (x.cut ll.earlier.2.1 ll.earlier.1 lr.earlier.2.1 lr.earlier.1).compare
    (y.cut l dl.earlier.1 r dr.earlier.1)

#assert_proof_axioms retain
#assert_proof_axioms held
#assert_proof_axioms heldPair
#print axioms heldPair
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
