import OneSource

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
open CommVerify.EventGraph Prehead

-- Exactly one NVL grant, the relaxed final refund. No slot wraps.
def queue : Queue 1 p e where
  tail := .nt
  signal k := if k = 0 then .w .nt else .ctl 4700 k
  upto _ := 1
  batch _ := 0
  locate _ _ _ _ := Nat.zero_le _
  published := by
    intro w wr eq
    rw [writer wr eq]
    exact .inr ⟨0,rfl,rfl,trivial⟩
  ordered := by
    intro i k lt wr
    rw [ite_eq_right (by omega : k ≠ 0)] at wr
    contradiction
  observe _ := .rd .nt 4800 0
  acquire _ lt := ⟨rfl,rfl,trivial,lt⟩
  compatible := by intros; trivial
  head := .nh
  ack _ := .w .nh
  paid h := h = 1
  refunds := by
    intro w wr eq
    rw [writer wr eq]
    exact .inr ⟨1,rfl,rfl,rfl,Nat.le_refl _⟩
  mid := by intros; omega
  submit := by intros; change 4800 < 6300; decide
  poll _ := .rd .nh 6400 0
  initial _ := 0
  admit := by intros; omega
  scopes := by intros; trivial

def batch (t : Nat) : GroupEnd p e where
  commit _ := .ctl t 0
  wait _ := .ctl (t+100) 0
  owner _ := 0
  issuer _ := 0
  same _ := rfl
  order _ := by change t < t+100; omega

def channel : Channel 1 p e where
  queue := queue
  send := batch 4400
  recv := batch 6000
  stamp := stamp
  mono := fun h => h
  exportAt _ := .ctl 4600 0
  beforePost _ _ := ⟨by change 4500 < 4600; decide, by change 4600 < 4700; decide⟩
  reserve _ := .ctl 4050 0
  emit _ := .ctl 4100 0
  reuse := by intros; omega
  tx _ := .ctl 5500 0
  ready _ := .ctl 5600 0
  early _ := false
  resume := by intros; change 5500 < 5600; decide
  commit := by intros; change 5600 < 6000; decide
  join _ _ _ _ _ := cross _ _ 6200 (by change 6100 < 6200; decide) (by change 6201 < 6300; decide)
  gate _ := .ctl 5100 0
  issue _ := .ctl 5200 0
  incoming _ _ := ⟨by change 4800 < 5100; decide, by change 5100 < 5200; decide⟩

def version (k : Nat) (a : Addr) : Versions 1 k p where
  put _ := .w a
  typed _ _ := ⟨rfl,fun no => no⟩
  cover q h _ wr eq := .inr ⟨q,h,rfl,writer wr eq⟩

theorem first {j : Nat} (lt : j < (ledger.jobs 0).length) : j = 0 := by
  change j < 1 at lt; omega

def deposit (b : Fin (Device.fields false)) : Deposit origins 0 channel b where
  cells := version 4 (.nvl b.val)
  tile := {
    shared := version 1 (.forward b.val)
    take := fun _ => .rd (.forward b.val) 4200 0
    fill := fun _ _ => rfl
    notify := by intros; change 3300 < 3400; decide
    rd := fun _ _ => ⟨by simp [p,access,time,projected]; try exact b.isLt,rfl⟩
    emit := channel.emit
    ordered := by
      intro j h
      rw [first h]
      change 4000 < 4100
      decide
    localView := by intros; change 3300 < 4200; decide
    reissue := origins.issue 0
    next := by intro i j lt h; have := first h; omega
    localReuse := by intro i j lt h; have := first h; omega
    out := {
      member := by intros; change 4100 < 4400; decide
      copy := fun _ _ => rfl
      drain := fun _ _ _ _ _ => ⟨by change 4200 < 4500; decide,by change 4300 < 4500; decide⟩
    }
  }
  emit := rfl
  reissue := rfl
  overwrite := by intro j lo h; have := first h; omega

def frame : Frame origins 0 where
  a := channel
  common := rfl
  ok := ok
  wire := deposit
  load i _ b := .rd (.nvl (1536+b.val)) 5000 i.val
  access l _ _ b := {
    read := by simp [p,access,time,projected]; omega
    addr := rfl
    arrive := cross _ _ 4900 (by change 4800 < 4900; decide) (by change 4901 < 5000; decide)
    leave := fun _ _ _ _ => cross _ _ 6200 (by change 5000 < 6200; decide) (by change 6201 < 6300; decide)
  }
  packed := by intro j h; rw [first h]; rfl
  base _ := 0
  disjoint := by decide +kernel
  row _ := 0
  index := {
    offset := fun j s => if j = 0 then 0 else if 1 = s.val then 1 else 0
    init := rfl
    broadcast := by intro j hj _ _; rw [first hj]; rfl
    advance := by
      intro j hj
      rw [first hj]
      decide +kernel
  }

def snapshot : Snapshot frame where
  exit := .ctl 8200 0
  finish := .ctl 8300 0
  start := .ctl 8400 0
  consumed := .ctl 8600 0
  addr j b := .dst j b.val
  inject := by intro i j b c eq; obtain ⟨h,k⟩ := Addr.dst.inj eq; exact ⟨h,Fin.ext k⟩
  write j b := .w (.dst (frame.row j) b.val)
  read i b := .rd (.dst i b.val) 8500 0
  wr _ _ _ := ⟨rfl,fun no => no,rfl⟩
  leaves := by intros; change 6100 < 8200; decide
  kernel := by change 8200 < 8300; decide
  rd _ _ b := ⟨by simp [p,access,time,projected,frame],rfl,by change 8400 < 8500; decide,by change 8500 < 8600; decide⟩
  owners j h b _ wr eq := .inr (.inr ⟨j,h,b,writer wr eq⟩)

def flow : Flow frame where
  snap := snapshot
  service b _ := .rd (.nvl b.val) 5300 0
  get b _ _ := {
    read := by simp [p,access,time,projected]
    addr := rfl
    notify := by change 5300 < 5500; decide
    view := ⟨4800,5200,5300,5100,true⟩
    observed := rfl
    issued := rfl
    served := rfl
    well := by simp [CommVerify.ProxySnapshot.Lookup.wellFormed]
    refresh := fun _ => Nat.le_refl _
    serial := fun _ co => False.elim co
  }
  tile b := {
    shared := version 1 (.receiver b.val)
    take := fun _ => .rd (.receiver b.val) 5800 0
    fill := fun _ _ => rfl
    notify := by intros; change 5400 < 5500; decide
    rd := fun _ _ => ⟨by simp [p,access,time,projected]; try exact b.isLt,rfl⟩
    emit := fun _ => .ctl 5700 0
    ordered := by intros; change 5600 < 5700; decide
    localView := by intros; change 5400 < 5800; decide
    reissue := frame.a.issue
    next := by intro i j lt h; have := first h; omega
    localReuse := by intro i j lt h; have := first h; omega
    out := {
      member := by intros; change 5700 < 6000; decide
      copy := fun _ _ => rfl
      drain := fun _ _ _ _ _ => ⟨by change 5800 < 6100; decide,by change 5900 < 6100; decide⟩
    }
  }
  post _ := .ctl 5700 0
  same _ := ⟨rfl,rfl⟩
  newIssue := by intro j h; have := first h; omega
  started := by intros; change 5200 < 5300; decide

theorem api : e.cause flow.snap.finish flow.snap.start := by change 8300 < 8400; decide

theorem nonempty : flow.Delivered := flow.close api

-- Exercise all five RF identities on every actual X byte and require
-- the single job to exist, excluding a vacuous empty witness.
theorem delivered : ledger.jobs 0 = [(1,0)] ∧ frame.row 0 = 0 ∧
    ∀ b : Fin 1536, flow.Linked 0 b :=
  ⟨rfl,rfl,nonempty.bytes 0 (by change 0 < 1; decide)⟩

#assert_proof_axioms flow
#assert_proof_axioms nonempty
#assert_proof_axioms delivered
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
