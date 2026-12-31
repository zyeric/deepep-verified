import ActiveCapture
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Sink
open Four

-- One output operand is one cell. The X bulk instruction has 384
-- word effects. Each ID store is a single 64-bit operand.
inductive Key where
  | x (w : Fin 384)
  | id (k : Fin 4)
  | wt (k : Fin 4)

def site : Key → Span
  | .x _ => outX
  | .id k => outID k.val
  | .wt k => outWt k.val

def part : Key → Nat
  | .x w => w.val
  | _ => 0

def unitCount (s : Span) := if s.op = 7 then 1 else s.bytes/4

theorem reverseOutput {s : Span} (h : s ∈ actual.outputs) (i : Nat) (b : i < unitCount s) :
    ∃ k, s = site k ∧ i = part k := by
  rw [template.2.2] at h
  simp only [List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at h
  rcases h with ((rfl|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩)
  · exact ⟨.x ⟨i,b⟩,rfl,rfl⟩
  · exact ⟨.id ⟨k,hk⟩,rfl,by simp [unitCount,outID] at b;change i = 0;omega⟩
  · exact ⟨.wt ⟨k,hk⟩,rfl,by simp [unitCount,outWt] at b;change i = 0;omega⟩

def byte (row : Nat) : Key → Nat
  | .x w => 1536*row+4*w.val
  | .id k => 32*row+8*k.val
  | .wt k => 16*row+4*k.val

def width : Key → Nat
  | .id _ => 8
  | _ => 4

-- Distinct arrays by opcode. Include all bytes, not just base addresses.
theorem noAlias {r t : Nat} {k l : Key} {i j : Nat} (hi : i < width k) (hj : j < width l)
    (same : (site k).op = (site l).op) (addr : byte r k+i = byte t l+j) :
    r = t ∧ k = l ∧ i = j := by
  cases k <;> cases l <;>
    simp [site,outX,outID,outWt,byte,width,Fin.ext_iff] at * <;> omega

variable {rs : List Row}
abbrev Ticket (rs : List Row) := Fin rs.length
def rowOf (i : Ticket rs) := rs[i].target

theorem once (h : aligned rs) {i j : Ticket rs} (eq : rowOf i = rowOf j) : i = j := by
  have sz : (rs.map Row.target).length = rs.length := List.length_map _
  apply Fin.ext
  apply (h.2.2.getElem_inj (hi:=by rw [sz];exact i.isLt) (hj:=by rw [sz];exact j.isLt)).mp
  simpa [rowOf] using eq

inductive Event (rs : List Row) where
  | ring (e : E)
  | store (i : Ticket rs) (k : Key)
  | finish
  | start
  | consume (i : Ticket rs) (k : Key)

def writeAt : Key → Nat
  | .x _ => 65
  | .id _ => 62
  | .wt _ => 66

theorem rangeAt (k : Key) : 60 < writeAt k ∧ writeAt k < 70 := by cases k <;> decide +revert

def atTime : Event rs → Nat
  | .ring e => 10*time e
  | .store i k => 10*first i + writeAt k
  | .finish => 70000
  | .start => 70001
  | .consume _ _ => 70002

def address : Event rs → Sum A (Nat × Key)
  | .ring e => .inl (addr e)
  | .store i k | .consume i k => .inr (rowOf i,k)
  | _ => .inl (0,0)

def mode : Event rs → Access
  | .ring e => kind e
  | .store .. => .write
  | .consume .. => .read
  | _ => .other

def writer : Event rs → Event rs
  | .ring e => .ring (Four.source e)
  | .consume i k => .store i k
  | z => z

variable (e : A → Nat)
def result (i : Ticket rs) : Key → Nat
  | .x w => (exec (body rs) e).readValue ((Four.view (body rs) e).load i (.x w))
  | .id k => (transform ((exec (body rs) e).readValue ((Four.view (body rs) e).load i (.idx k)))
      ((exec (body rs) e).readValue ((Four.view (body rs) e).load i (.wt k)))).1
  | .wt k => (transform ((exec (body rs) e).readValue ((Four.view (body rs) e).load i (.idx k)))
      ((exec (body rs) e).readValue ((Four.view (body rs) e).load i (.wt k)))).2

def program (rs : List Row) : Program (Event rs) (Sum A (Nat × Key)) Nat where
  access := mode
  address := address
  writeValue
    | .ring u => (prog (body rs) e).writeValue u
    | .store i k => result e i k
    | _ => 0
  programOrder
    | .ring u, .ring v => (prog (body rs) e).programOrder u v
    | .store i a, .store j b => i = j ∧ ∃ k, a = .id k ∧ b = .wt k
    | .start, .consume .. => True
    | _, _ => False
  initializes
    | .ring u => (prog (body rs) e).initializes u
    | _ => False
  release
    | .ring u => (prog (body rs) e).release u
    | _ => False
  acquire
    | .ring u => (prog (body rs) e).acquire u
    | _ => False
  scopeCompatible _ _ := True

def run (rs : List Row) : Execution (Event rs) Nat where
  readsFrom := writer
  readValue u := (program e rs).writeValue (writer u)
  cause u v := atTime u < atTime v
  coherence u v := mode u = .write ∧ mode v = .write ∧ address u = address v ∧ atTime u < atTime v

theorem early (h : aligned rs) (i : Ticket rs) : first i < 6900 := by
  have := i.isLt
  have len := h.1
  unfold first;split <;> omega

theorem valid (h : aligned rs) {u : Event rs} (rd : mode u = .read) :
    mode (writer u) = .write ∧ address (writer u) = address u ∧ atTime (writer u) < atTime u := by
  cases u with
  | ring r =>
    obtain ⟨wr,eq,lt⟩ := legal (u:=r) rd
    exact ⟨wr,congrArg Sum.inl eq,Nat.mul_lt_mul_of_pos_left lt (by decide)⟩
  | consume i k => exact ⟨rfl,rfl,by simp only [writer,atTime];have := early h i;have := rangeAt k;omega⟩
  | _ => contradiction

#assert_proof_axioms reverseOutput
#assert_proof_axioms noAlias
end Sink
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
