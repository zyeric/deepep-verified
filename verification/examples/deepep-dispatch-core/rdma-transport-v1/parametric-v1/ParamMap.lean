import ParamAdmission
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch (Cmd Inst Base idUnique addPair W32)
namespace Q
variable {q : Q}

def readSite : Use → Cmd × Lane
  | .x _ => (.takeX,0)
  | .domain l | .mask l => (.header,l)
  | .idx k => (.index,⟨k.val,by omega⟩)
  | .weight k => (.weight,⟨k.val,by omega⟩)

def writeSite : F → Cmd × Lane
  | .x _ => (.putX,0)
  | .domain | .mask => (.putMeta,0)
  | .idx k => (.putId,⟨k.val,by omega⟩)
  | .weight k => (.putWt,⟨k.val,by omega⟩)

def within : F → Nat
  | .x w => 4*w.val
  | .mask => 4
  | _ => 0

def outputBytes : F → Nat
  | .idx _ => 8
  | _ => 4

def cover (off len i : Nat) := off ≤ i ∧ i < off+len

-- Normalized activity keyed by ticket, lane and command, plus the sole
-- implicit store. This is a projection of the probes, not an instruction trace.
def logged (j : q.I) (code lane : Nat) :=
  (code=1 ∧ lane<32) ∨ ((code=2 ∨ code=6) ∧ lane=0) ∨
  ((code=3 ∨ code=4 ∨ code=7 ∨ code=8) ∧ lane<4) ∨
  (code=q.refund j ∧ (code=9 ∨ code=10) ∧ lane=0)

def occurs (img : Image) (z : Port) (p : Prefix) (j : q.I) (l : Lane) (c : Cmd) (u : Inst) :=
  (logged j c.id l.val ∨ (c=.putMeta ∧ active p j l c)) ∧ u=inst img z j l c

theorem exhaustive {p : Prefix} (h : q.Valid) (hp : p.matchesQ q)
    (img : Image) (z : Port) (j : q.I) (l : Lane) (c : Cmd) (u : Inst) :
    occurs img z p j l c u ↔ active p j l c ∧ u=inst img z j l c := by
  rw [occurs,h.gate hp]
  obtain ⟨a,b,_⟩ := h.refundAt j
  simp only [needed] at a b
  have lt := l.isLt
  cases c <;> simp [logged,Cmd.id,needed] <;> omega

def links (h : q.Valid) (e : q.Ex) (j : q.I) (l : Lane) (c : Cmd) (i : Nat) :=
  (∃ a : Use, readSite a = (c,l) ∧ cover (within a.field) 4 i ∧
    e.readsFrom (.load j a) = .put j a.field ∧ e.cause (.load j a) (.pay (h.endpoint j))) ∨
  (∃ f : F, writeSite f = (c,l) ∧ cover (within f) (outputBytes f) i ∧
    e.readsFrom (.fetch j f) = .emit j f) ∨
  (l.val=0 ∧ j.val+1=q.batch j ∧
   ((c=.credit ∧ q.batch j<q.n) ∨ (c=.last ∧ q.batch j=q.n)))

namespace Run
variable {p : Prefix} {h : q.Valid} {d : Input} {v : Values q} {e : q.Ex} (r : Run d h v e)
include r

theorem reverseByte (hp : p.matchesQ q) (img : Image) (z : Port) (j : q.I)
    (l : Lane) (c : Cmd) (u : Inst) (op : occurs img z p j l c u) (i : Nat) (hi : i < u.width) :
    links h e j l c i := by
  obtain ⟨pred,rfl⟩ := (exhaustive h hp img z j l c u).mp op
  have take := (h.gate hp j l c).mp pred
  have rd (a : Use) (eq : readSite a = (c,l)) (co : cover (within a.field) 4 i) :
      links h e j l c i := .inl ⟨a,eq,co,r.slot j a,r.depart j a⟩
  have wr (f : F) (eq : writeSite f = (c,l)) (co : cover (within f) (outputBytes f) i) :
      links h e j l c i := .inr (.inl ⟨f,eq,co,r.output j f⟩)
  cases c <;> simp only [needed] at take <;> simp only [inst,Cmd.width] at hi
  · by_cases b : i<4
    · exact wr .domain (by rw [show l=0 from Fin.ext take];rfl) (by simp [cover,within,outputBytes];omega)
    · exact wr .mask (by rw [show l=0 from Fin.ext take];rfl) (by simp [cover,within,outputBytes];omega)
  · by_cases b : i<4
    · exact rd (.domain l) rfl (by simp [cover,Use.field,within];omega)
    · exact rd (.mask l) rfl (by simp [cover,Use.field,within];omega)
  · exact rd (.x ⟨i/4,by omega⟩) (by rw [show l=0 from Fin.ext take];rfl)
      (by simp [cover,Use.field,within];omega)
  · exact rd (.idx ⟨l.val,take⟩) rfl ⟨Nat.zero_le _,hi⟩
  · exact rd (.weight ⟨l.val,take⟩) rfl ⟨Nat.zero_le _,hi⟩
  · exact wr (.x ⟨i/4,by omega⟩) (by rw [show l=0 from Fin.ext take];rfl)
      (by simp [cover,within,outputBytes];omega)
  · exact wr (.idx ⟨l.val,take⟩) rfl ⟨Nat.zero_le _,hi⟩
  · exact wr (.weight ⟨l.val,take⟩) rfl ⟨Nat.zero_le _,hi⟩
  · exact .inr (.inr ⟨take.1,take.2.1,.inr ⟨rfl,take.2.2⟩⟩)
  · exact .inr (.inr ⟨take.1,take.2.1,.inl ⟨rfl,take.2.2⟩⟩)
end Run

theorem mapped {p : Prefix} (h : q.Valid) (hp : p.matchesQ q)
    (img : Image) (z : Port) (j : q.I) (a : Use) (f : F) :
    (let (c,l) := readSite a
     occurs img z p j l c (inst img z j l c) ∧ within a.field+4 ≤ c.width) ∧
    (let (c,l) := writeSite f
     occurs img z p j l c (inst img z j l c) ∧ within f+outputBytes f ≤ c.width) := by
  constructor
  · cases a <;> simp [readSite,exhaustive h hp,h.gate hp,needed,within,Cmd.width,Use.field] <;> omega
  · cases f <;> simp [writeSite,exhaustive h hp,h.gate hp,needed,within,Cmd.width,outputBytes] <;> omega

#assert_proof_axioms mapped
#assert_proof_axioms Run.reverseByte
end Q
end CommVerify.DeepEP.Normal
