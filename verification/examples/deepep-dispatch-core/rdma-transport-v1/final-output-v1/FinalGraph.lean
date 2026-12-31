import DualSafety
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

abbrev J := Fin 128
abbrev W := Fin 384
abbrev K := Fin 4

inductive Field
  | x (w : W) | header (m : Fin 2) | id (k : K) | wt (k : K)
  deriving DecidableEq
inductive Port
  | tile (w : W)
  | out (field : Field)
  deriving DecidableEq
inductive Step
  | ready | issue | waited | joined
inductive Evt
  | prior (cell : Nat × Port)
  | wr (j : J) (p : Port)
  | rd (j : J) (p : Port)
  | step (j : J) (s : Step)
  | finish

abbrev Bus := Sum Node Evt
abbrev History := Execution Bus Nat
abbrev Values := J → Port → Nat
abbrev Old := Nat × Port → Nat
abbrev embed (u : Node) : Bus := .inl u
abbrev add (e : Evt) : Bus := .inr e
def load (j : J) (v : Use) := embed (.dense (.load j v))
def pay (b : Frame) (j : J) := embed (.dense (.pay (b.s.seen j)))
def dst (b : Frame) (j : J) := (b.s.row j).target

-- All generations use the same warp-local shared tile. Output rows
-- are scattered to real destination indices, without a ticket in their address.
def location (b : Frame) (j : J) (p : Port) : Nat × Port :=
  (match p with | .tile _ => 0 | .out _ => dst b j, p)
def address (b : Frame) : Evt → Nat × Port
  | .prior c => c
  | .wr j p | .rd j p => location b j p
  | _ => (0,.tile 0)
def access : Evt → Access
  | .prior _ | .wr .. => .write
  | .rd .. => .read
  | _ => .other
def value (z : Old) (v : Values) : Evt → Nat
  | .prior c => z c
  | .wr j p => v j p
  | _ => 0
def init : Evt → Prop
  | .prior _ => True
  | _ => False

noncomputable def program (b : Frame) (x y : Body) (z : Old) (v : Values) :
    Program Bus (Sum (Sum Addr Cell) (Nat × Port)) Nat where
  access := Sum.elim (b.program x y).access access
  address := Sum.elim (Sum.inl ∘ (b.program x y).address) (Sum.inr ∘ address b)
  writeValue := Sum.elim (b.program x y).writeValue (value z v)
  programOrder a c := match a,c with
    | .inl u,.inl w => (b.program x y).programOrder u w
    | _,_ => False
  release := Sum.elim (b.program x y).release (fun _ => False)
  acquire := Sum.elim (b.program x y).acquire (fun _ => False)
  initializes := Sum.elim (b.program x y).initializes init
  scopeCompatible _ _ := True

def down (X : History) : Execution Node Nat where
  readValue u := X.readValue (embed u)
  readsFrom u := (X.readsFrom (embed u)).elim id (fun _ => u)
  cause u w := X.cause (embed u) (embed w)
  coherence u w := X.coherence (embed u) (embed w)

def baseTime (b : Frame) (j : J) := 100*b.s.rx j (.x 0)
def timing (b : Frame) (j : J) :=
  0 < baseTime b j ∧ baseTime b j + 550 < 100*(100*b.s.ack (b.s.seen j)+90) ∧
  (∀ i : J, i.val = j.val+1 → baseTime b j + 550 < baseTime b i - 100) ∧
  baseTime b j + 550 < 100000000

structure Layout (b : Frame) : Prop where
  valid : b.Valid
  schedule : ∀ j : J, timing b j

theorem Layout.sep {b} (h : Layout b) {i j : J} (lt : i.val < j.val) :
    baseTime b i + 550 < baseTime b j - 100 := by
  suffices ∀ n, ∀ k : J, k.val = n → i.val < n →
      baseTime b i + 550 < baseTime b k - 100 from this _ j rfl lt
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro k eq l
    by_cases e : i.val = n
    · exact (h.schedule i).2.2.1 k (by omega)
    let m : J := ⟨n,by omega⟩
    have := ih m rfl (by omega)
    have := (h.schedule m).2.2.1 k eq
    omega

theorem Layout.inject {b} (h : Layout b) {i j} (e : dst b i = dst b j) : i = j := by
  obtain ⟨u,ai,ti,ri,_⟩ := h.valid.fits i
  obtain ⟨v,aj,tj,rj,_⟩ := h.valid.fits j
  unfold dst at e
  rw [ri,rj,ti,tj] at e
  have a : b.src i = b.src j := Fin.ext (by omega)
  have id : b.q i = b.q j := by omega
  rw [a,id,aj] at ai
  exact Fin.ext ai.symm

#assert_proof_axioms Layout.inject
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
