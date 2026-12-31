import ECReuseWords
import ECSerialCut

/-!
A separate logical projection of all pre-cut landing reads for one
destination, including skips and copies not yet consumed. One abstract
store per word actually read in that prefix, timestamped at admission
*after* any same-attempt sample. This is a strengthened serial program.
No RDMA arrival timestamp or CUDA / proxy order is inferred here.
-/
namespace EveningC.Reuse.Projection
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Program Execution Consistent)
open EveningC.SerialCut (Time Schedule program execution prior)
open ForwardCredit (Use)
open scoped Classical

variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R} {s : S}
  {n i q t p j q' : Nat} {op : Use} {f : F} {a : Direct.Bytes B d}

inductive Op where
  | put (c : D) (s : S) (q : Nat) (f : F)
  | get (c : D) (s : S) (r : R) (q : Nat) (kind : Use) (i : Nat) (f : F)
  | port (i : Nat)

def sites : Sites Op where
  load := Op.get
  close _ _ := Op.port
  report _ _ _ := Op.port
  vote _ _ _ := Op.port
  issue _ _ := Op.port
  applyAt _ _ := Op.port
  sample _ _ := Op.port

def mapping (v : Pair.Trace B) (d : D) (n : Nat) : Direct.Map v d n Op Direct.Cell where
  addr := id
  write
    | .rdma c s _ f, q => .put c s q f
    | _, _ => .port 0
  read
    | x, .rdma f => .get x.item.point.channel x.item.source x.r x.item.ticket .copy x.item.clock f
    | _, _ => .port 0

def AtRead (v : Pair.Trace B) (d : D) (n : Nat) (c : D) (s : S) (r : R)
    (q : Nat) (op : Use) (i : Nat) (f : F) :=
  Access (v.channel c) d s r q op i ∧ i < n ∧ ReadsWord op f

def Used (v : Pair.Trace B) (d : D) (n : Nat) (c : D) (s : S) (q : Nat) (f : F) :=
  ∃ r op i, AtRead v d n c s r q op i f

def HasPack (v : Pair.Trace B) (d : D) (n : Nat) (c : D) (s : S) (q : Nat) :=
  ∃ t p, Reserved v d n c s q t p

noncomputable def mode (v : Pair.Trace B) (d : D) (n : Nat) :
    Op → CommVerify.EventGraph.Access
  | .put c s q f => if Used v d n c s q f then .write else .other
  | .get c s r q op i f => if AtRead v d n c s r q op i f then .read else .other
  | .port .. => .other

def address : Op → Direct.Cell
  | .put c s q f => .rdma c s (q%4) f
  | .get c s _ q _ _ f => .rdma c s (q%4) f
  | .port _ => .output 0 0 .mask

def source : Op → Op
  | .get c s _ q _ _ f => .put c s q f
  | e => e

noncomputable def stamp (v : Pair.Trace B) (d : D) (n : Nat) : Op → Time
  | .put c s q _ =>
    if h : HasPack v d n c s q then (h.choose_spec.choose,1) else (0,1)
  | .get _ _ _ _ _ i _ => (i,0)
  | .port i => (i,0)

noncomputable def value (v : Pair.Trace B) (n : Nat) (a : Direct.Bytes B d) : Op → Nat
  | .put c s q f => if h : HasPack v d n c s q then packet a c s h.choose f else 0
  | _ => 0

noncomputable def schedule (v : Pair.Trace B) (n : Nat) (a : Direct.Bytes B d) :
    Schedule Op Direct.Cell :=
  ⟨mode v d n,address,value v n a,stamp v d n,source⟩

theorem putTime (h : Reserved v d n c s q t p) (f : F) :
    stamp v d n (.put c s q f) = (p,1) := by
  have has : HasPack v d n c s q := ⟨t,p,h⟩
  rw [stamp,dite_eq_left has]
  have picked := has.choose_spec.choose_spec
  have id := ticketUnique picked.member h.member (picked.ticket.trans h.ticket.symm)
  have pack := h.pack
  rw [← id] at pack
  exact congrArg (fun k => (k,1)) (Native.Joint.packUnique picked.pack pack)

theorem data (v : Pair.Trace B) (n : Nat) (a : Direct.Bytes B d) :
    LandingWords (program (schedule v n a)) (mapping v d n) a := by
  intro c s q t p h f _
  change value v n a (.put c s q f) = _
  have has : HasPack v d n c s q := ⟨t,p,h⟩
  rw [value,dite_eq_left has]
  have picked := has.choose_spec.choose_spec
  rw [ticketUnique picked.member h.member (picked.ticket.trans h.ticket.symm)]

theorem writes (h : Used v d n c s q f) : mode v d n (.put c s q f) = .write := by
  rw [mode,ite_eq_left h]

theorem reads (h : AtRead v d n c s r q op i f) :
    mode v d n (.get c s r q op i f) = .read := by
  rw [mode,ite_eq_left h]

theorem classify {w : Op} (type : mode v d n w = .write)
    (addr : address w = .rdma c s (q%4) f) :
    ∃ q', Used v d n c s q' f ∧ q%4 = q'%4 ∧ w = .put c s q' f := by
  cases w with
  | port => contradiction
  | get => rw [mode] at type; split at type <;> contradiction
  | put c' s' q' f' =>
    rw [mode] at type
    split at type
    · rename_i used
      rw [address] at addr
      obtain ⟨rfl,rfl,slot,rfl⟩ := Direct.Cell.rdma.inj addr
      exact ⟨q',used,slot.symm,rfl⟩
    · contradiction

theorem layout (cold : v.state 0 = Pair.initial B) (n : Nat) (a : Direct.Bytes B d) :
    LandingLayout (program (schedule v n a)) (mapping v d n) sites := by
  constructor
  · intro c s r q op i act inside f field
    have touch : AtRead v d n c s r q op i f := ⟨act,inside,field⟩
    exact ⟨reads touch,writes ⟨r,op,i,touch⟩,fun p => p,rfl,rfl⟩
  · intro c s q f w type addr
    obtain ⟨q',⟨_,_,_,act,inside,field⟩,slot,eq⟩ :=
      classify (v := v) (d := d) (n := n) (q := q) (c := c) (s := s) (f := f) type addr
    obtain ⟨t,p,pack,_⟩ := act.reservation cold field.request inside
    exact .inr ⟨q',t,p,pack,slot,eq⟩

theorem supply (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    (read : AtRead v d n c s r q op i f) :
    prior (schedule v n a) (.put c s q f) (.get c s r q op i f) := by
  obtain ⟨_,_,h,lt⟩ := read.1.reservation cold read.2.2.request read.2.1
  change SerialCut.lt (stamp v d n (.put c s q f)) (i,0)
  rw [putTime h]
  exact .inl lt

theorem handover (cold : v.state 0 = Pair.initial B) (n : Nat) (a : Direct.Bytes B d)
    (X : Execution Op Nat) :
    Handover (program (schedule v n a)) X (mapping v d n) sites := by
  constructor
  · intro c s r q op i act inside f field
    exact .localOrder (supply cold a ⟨act,inside,field⟩)
  · intro c s r q grant send land b e report seq _ op i _ _ ie f _
    exact ⟨.localOrder (.inl ie),.localOrder (.inl seq.clocks.2.2.2.1)⟩
  · intro c s r q amount grant send land b e report k row _
    exact ⟨.localOrder (.inl row.decision.1),.localOrder (.inl row.decision.2)⟩
  intro c s t p grant applyAt read request amount paid early
  have bill := paid.bill.actual
  refine ⟨.localOrder (.inl bill.cover.before),.localOrder (.inl bill.clocks.1),?_⟩
  intro f _
  have pack : Reserved v d n c s ((B.slice c).ticket d s t) t p :=
    ⟨early,bill.packed,bill.ticket,rfl⟩
  apply Direct.Link.localOrder
  change SerialCut.lt (read,0) (stamp v d n (.put c s ((B.slice c).ticket d s t) f))
  rw [putTime pack]
  rcases Nat.eq_or_lt_of_le bill.clocks.2 with eq|lt
  · exact .inr ⟨eq,Nat.zero_lt_one⟩
  · exact .inl lt

#assert_proof_axioms putTime
#assert_proof_axioms data
#assert_proof_axioms layout
#assert_proof_axioms handover
#print axioms handover
end EveningC.Reuse.Projection
