import TraceData
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- Keep one NVL FIFO of the measured launch. A location is the
-- allocation owner (logical rank) and byte displacement in its NVL arena.
abbrev A := Nat × Nat
abbrev Col := Fin 396
def offset (ch src slot b : Nat) := ((ch*8 + src)*4 + slot)*1584 + b
def data (j : Nat) (c : Col) : A := (15,offset 0 0 (j%4) (4*c.val))
def head : A := (8,101376 + 2*128 + 7*4)
def tailCell : A := (15,101376 + 2*128 + 64)

theorem isolate (owner ch src slot b j : Nat) (c : Col)
    (hs : src < 8) (hi : slot < 4) (hb : b < 1584)
    (eq : (owner,offset ch src slot b) = data j c) :
    owner = 15 ∧ ch = 0 ∧ src = 0 ∧ slot = j%4 ∧ b = 4*c.val := by
  simp [data,offset] at eq
  omega

theorem controls (j : Nat) (c : Col) : data j c ≠ head ∧ data j c ≠ tailCell := by
  simp [head,tailCell,data,offset]
  omega

theorem same (i j : Nat) (b c : Col) :
    data i b = data j c ↔ i%4 = j%4 ∧ b = c := by
  simp [data,offset,Fin.ext_iff]
  omega

-- 384 X words, two words of metadata (one 64-bit LDG per lane),
-- four IDs, four weights. No reads of the two padding words.
inductive Use where
  | x (b : Fin 384)
  | header (lane : Fin 32) (part : Fin 2)
  | idx (k : Fin 4)
  | wt (k : Fin 4)
  deriving DecidableEq

def Use.col : Use → Col
  | .x b => ⟨b.val,by omega⟩
  | .header _ i => ⟨384+i.val,by omega⟩
  | .idx k => ⟨386+k.val,by omega⟩
  | .wt k => ⟨390+k.val,by omega⟩

def Use.lane : Use → Fin 32
  | .x _ => 0
  | .header l _ => l
  | .idx k | .wt k => ⟨k.val,by omega⟩

def selected (b l : Nat) :=
  (b < 384 ∧ l = 0) ∨ (384 ≤ b ∧ b < 386 ∧ l < 32) ∨
  (386 ≤ b ∧ b < 394 ∧ l = (b-386)%4)

theorem footprint (b l : Nat) : selected b l ↔ ∃ u : Use, u.col.val = b ∧ u.lane.val = l := by
  constructor
  · rintro (⟨lt,rfl⟩|⟨lo,hi,h⟩|⟨lo,hi,rfl⟩)
    · exact ⟨.x ⟨b,lt⟩,rfl,rfl⟩
    · exact ⟨.header ⟨l,h⟩ ⟨b-384,by omega⟩,by simp [Use.col];omega,rfl⟩
    · by_cases h : b < 390
      · exact ⟨.idx ⟨b-386,by omega⟩,by simp [Use.col];omega,by simp [Use.lane];omega⟩
      · exact ⟨.wt ⟨b-390,by omega⟩,by simp [Use.col];omega,by simp [Use.lane];omega⟩
  · rintro ⟨u,rfl,rfl⟩
    cases u <;> simp [Use.col,Use.lane,selected] <;> omega

def stream := Device.jobs FullJoin.Sampled.measured 7
theorem size : stream.length = 128 := whole
theorem amount : snap.length = 128 := groups.1.symm.trans whole
def itemAt (j : Nat) := stream[j]?.getD (0,0)
theorem atJ (j : Nat) (h : j < stream.length) : itemAt j = stream[j] := by
  simp [itemAt,List.getElem?_eq_getElem h]

-- Body and padding may be arbitrary. Only X[0], metadata and the
-- eight TopK operands are fixed by the tag and source table.
abbrev Body := Nat → Col → Nat
def word (x : Body) (j : Nat) (c : Col) :=
  let z := itemAt j
  let v := src z.1 z.2 ⟨(c.val-386)%4,by omega⟩
  if c.val = 0 then mark 0 (tok ids ids) z
  else if c.val = 384 then z.1.val else if c.val = 385 then 128
  else if 386 ≤ c.val ∧ c.val < 390 then v.1%4294967296
  else if 390 ≤ c.val ∧ c.val < 394 then v.2 else x j c

theorem weights (x : Body) (j : Nat) (k : Fin 4) :
    word x j (.wt k : Use).col = (src (itemAt j).1 (itemAt j).2 k).2 := by
  have eq : ((390+k.val)-386)%4 = k.val := by omega
  simp [word,Use.col,eq,show 390+k.val < 394 by omega]
  (repeat' split) <;> first | omega | rfl

#assert_proof_axioms footprint
#assert_proof_axioms isolate
#assert_proof_axioms weights

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
