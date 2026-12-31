/-!
Expert occurrences for two domains, eight readers per domain and four
positions per token. Source and token are model provenance. The local
expert and weight word are sampled fields. An index of minus one is
padding. The weight word zero is data.
-/
namespace Q1.OccurrenceDelivery

abbrev Src := Fin 2
abbrev Pos := Fin 4
abbrev Dest := Fin 2 × Fin 8
abbrev Tok := Src × Nat
abbrev Key := Dest × Tok

def invalid : Nat := 18446744073709551615

structure Batch where
  length : Src → Nat
  idx : Tok → Pos → Nat
  weightBits : Tok → Pos → Nat

structure Layout where
  lo : Dest → Nat
  width : Dest → Nat

def InBatch (b : Batch) (p : Tok) : Prop := p.2 < b.length p.1

def Legal (b : Batch) : Prop :=
  ∀ p, InBatch b p → ∀ k, (b.idx p k = invalid ∨ b.idx p k < 2147483648) ∧
    b.weightBits p k < 4294967296

def Fits (l : Layout) : Prop := ∀ z, l.lo z + l.width z < 2147483648

def Owns (l : Layout) (z : Dest) (e : Nat) : Prop :=
  l.lo z ≤ e ∧ e < l.lo z + l.width z

instance (l : Layout) (z : Dest) (e : Nat) : Decidable (Owns l z e) := by
  unfold Owns
  infer_instance

def Chosen (b : Batch) (l : Layout) (z : Dest) (p : Tok) : Prop :=
  InBatch b p ∧ ∃ k, Owns l z (b.idx p k)

/-- Choose the destination from the expert partition alone. The fallback
    is unreachable on valid inputs satisfying Routing. -/
def destinations : List Dest :=
  (List.finRange 2).flatMap fun d => (List.finRange 8).map (fun r => (d,r))

def owner (l : Layout) (e : Nat) : Dest :=
  (destinations.find? (fun z => decide (Owns l z e))).getD (0,0)

structure Routing (b : Batch) (l : Layout) : Prop where
  legal : Legal b
  fits : Fits l
  exactOwner : ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid → ∀ z,
    Owns l z (b.idx p k) ↔ z = owner l (b.idx p k)

/-- Entry and Wire keep the position until after the multiplicity proof. -/
structure Entry where
  tok : Tok
  pos : Pos
  expert : Nat
  weightBits : Nat
  deriving DecidableEq, Repr

structure Wire where
  dst : Dest
  tok : Tok
  pos : Pos
  localExpert : Nat
  weightBits : Nat
  deriving DecidableEq, Repr

structure Payload where
  tok : Tok
  expert : Nat
  weightBits : Nat
  deriving DecidableEq, Repr

structure Message where
  dst : Dest
  tok : Tok
  localExpert : Nat
  weightBits : Nat
  deriving DecidableEq, Repr

def Entry.erase (x : Entry) : Payload := ⟨x.tok,x.expert,x.weightBits⟩
def Wire.erase (w : Wire) : Message := ⟨w.dst,w.tok,w.localExpert,w.weightBits⟩

def encode (l : Layout) (x : Entry) : Wire :=
  let z := owner l x.expert
  ⟨z,x.tok,x.pos,x.expert - l.lo z,x.weightBits⟩

def decode (l : Layout) (w : Wire) : Entry :=
  ⟨w.tok,w.pos,l.lo w.dst + w.localExpert,w.weightBits⟩

def dispatch (l : Layout) (x : Payload) : Message :=
  let z := owner l x.expert
  ⟨z,x.tok,x.expert - l.lo z,x.weightBits⟩

def recover (l : Layout) (w : Message) : Payload :=
  ⟨w.tok,l.lo w.dst + w.localExpert,w.weightBits⟩

def tokens (b : Batch) : List Tok :=
  (List.finRange 2).flatMap fun s => (List.range (b.length s)).map (fun t => (s,t))

def sendAt (b : Batch) (p : Tok) (k : Pos) : Option Entry :=
  if b.idx p k = invalid then none else some ⟨p,k,b.idx p k,b.weightBits p k⟩

def sent (b : Batch) : List Entry :=
  (tokens b).flatMap fun p => (List.finRange 4).filterMap (sendAt b p)

/-- Only a key and four pairs of observed fields enter the receive side.
    The key retains model provenance even if two sources send equal data. -/
structure Row where
  dst : Dest
  tok : Tok
  idx : Pos → Int
  weightBits : Pos → Nat

def Row.key (r : Row) : Key := (r.dst,r.tok)

def Row.atPos (r : Row) (k : Pos) : Option Wire :=
  if 0 ≤ r.idx k then some ⟨r.dst,r.tok,k,(r.idx k).toNat,r.weightBits k⟩ else none

def Row.expand (r : Row) : List Wire := (List.finRange 4).filterMap (r.atPos)

def received (rows : List Row) : List Wire := rows.flatMap Row.expand

/-- A local specification used in the proof, never to construct received. -/
def expected (b : Batch) (l : Layout) (z : Dest) (p : Tok) (k : Pos) : Int × Nat :=
  if Owns l z (b.idx p k) then (((b.idx p k - l.lo z : Nat) : Int),b.weightBits p k)
  else (-1,0)

structure RowsOK (b : Batch) (l : Layout) (rows : List Row) : Prop where
  once : (rows.map Row.key).Nodup
  keys : ∀ z p, (z,p) ∈ rows.map Row.key ↔ Chosen b l z p
  fields : ∀ r ∈ rows, ∀ k, (r.idx k,r.weightBits k) = expected b l r.dst r.tok k

def validSent (b : Batch) : List Payload := (sent b).map Entry.erase
def validReceived (rows : List Row) : List Message := (received rows).map Wire.erase

/-- The public list statements drop only the TopK position. -/
structure Delivery (b : Batch) (l : Layout) (rows : List Row) : Prop where
  tagged : (received rows).Perm ((sent b).map (encode l))
  leftInv : ∀ x ∈ sent b, decode l (encode l x) = x
  delivered : (validReceived rows).Perm ((validSent b).map (dispatch l))
  inverse : ∀ x ∈ validSent b, recover l (dispatch l x) = x
  restored : ((validReceived rows).map (recover l)).Perm (validSent b)
  length : (validReceived rows).length = (validSent b).length

end Q1.OccurrenceDelivery
