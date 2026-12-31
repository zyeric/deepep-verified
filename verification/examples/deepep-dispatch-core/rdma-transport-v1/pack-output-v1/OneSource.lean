import OneGraph

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
open CommVerify.EventGraph Prehead

-- All eight readers inspect the same bitmap. Exactly reader 0 hits.
def group (s : Fin 2) := columnsOf (if s = 1 then [0] else [])
def offers (s : Fin 2) (r : Peer) : Offers := if s = 1 then expand [[r == 0]] else []
def jobs (r : Peer) : List (Fin 2 × Nat) := if r = 0 then [(1,0)] else []

def pc (s : Fin 2) (r : Peer) (i : Lane) (k : Nat) : E :=
  if k = 5 ∧ i = 1 ∧ s = 1 then .w (.report s r true)
  else if k = 4*s.val+3 ∧ i = 0 then .w (.report s r false)
  else if k = 2 ∧ i = 0 ∧ s = 1 then .rd (.rd 1540) 3000 r.val
  else .ctl (1000+1000*k+i.val) (s.val*256+r.val*32+i.val)

theorem clock (s : Fin 2) (r : Peer) (i : Lane) (k : Nat) :
    stamp (pc s r i k) = 1000+1000*k+i.val := by
  unfold pc
  split
  · next h => rw [h.1,h.2.1]; rfl
  split
  · next h => rw [h.1,h.2]; simp only [stamp,time,Fin.val_zero, Bool.false_eq_true,ite_false]; omega
  split
  · next h => rw [h.1,h.2.1]; rfl
  rfl

theorem only {s : Fin 2} {q : Nat} (h : q < (group s).count) : s = 1 ∧ q = 0 := by
  simp [group,columnsOf] at h
  split at h <;> simp_all

theorem present {s : Fin 2} {q : Nat} {r : Peer} (h : (s,q) ∈ jobs r) :
    s = 1 ∧ q = 0 ∧ r = 0 := by
  unfold jobs at h; split at h <;> simp_all

theorem bound (r : Peer) : (jobs r).length ≤ 1 := by unfold jobs; split <;> decide

def ledger : Ledger e offers pc where
  jobs := jobs
  covered := by
    intro s r q
    cases q with
    | zero => revert s r; decide +kernel
    | succ q =>
      have h : ∀ a i, (traces (offers a i) 0).flatten.length ≤ 1 := by decide +kernel
      rw [List.getElem?_eq_none (Nat.le_trans (h s r) (by omega : 1 ≤ q+1))]
      simp [jobs]
  unique := by decide +kernel
  ordered := by decide +kernel
  bytes := 1584
  positive := by decide
  limit := by decide
  service _ r _ b := .rd (.rd b.val) 3200 r.val
  tx r _ := .ctl 3400 r.val
  notify _ _ _ := by change 3200 < 3400; decide
  resume := by
    intro r g
    change 3400 < stamp (pc _ r 0 _)
    rw [clock]
    omega

def again : ledger.Reissue p stamp where
  issue r _ := .ctl 3150 r.val
  po := by
    intro r g j next
    change Fin (jobs r).length at g j
    have h : (ledger.jobs r).length ≤ 1 := bound r
    omega
  start _ _ _ := by change 3150 < 3200; decide

theorem sites (s : Fin 2) : Sites (group s) p e offers pc s where
  length := by revert s; decide +kernel
  po := by
    intro r i a b _ _ earlier
    change stamp (pc s r i a) < stamp (pc s r i b)
    rw [clock,clock]
    omega
  sync := by
    intro r v _ j nz
    have diff : j.val ≠ 0 := fun eq => nz (Fin.ext eq.symm)
    change stamp (pc s r 0 _) < stamp (pc s r j _)
    rw [clock,clock]
    omega
  mask := by
    intro r q lt
    obtain ⟨rfl,rfl⟩ := only lt
    change p.access (.rd (.rd 1540) 3000 r.val) = .read
    simp [p,access,time,projected]
  branch := by
    intro r q lt
    obtain ⟨rfl,rfl⟩ := only lt
    revert r; decide +kernel

-- A single slot, so no positive RDMA credit is polled or required.
def ret (s : Fin 2) (b : Nat) : Return (group s) [] p e where
  credit := .credit s
  issue _ := .ctl 8100 s.val
  poll _ := .rd (.credit s) 10 s.val
  replace _ := .w (.rd b)
  writers := by
    intro w wr eq
    rw [writer wr eq]
    exact .inl rfl
  released := by simp
  sampled := by
    have h : ∀ x : Fin 2, ∀ a, ∀ j : Fin ((group x).rows a).length,
        ((group x).rows a)[j].head = 0 := by decide +kernel
    intro a j nz; exact False.elim (nz (h s a j))
  system := by simp

def tail (s : Fin 2) : Tail (group s).count p where
  cell := .rt s
  signal _ := .w (.rt s)
  poll r _ := .rd (.rt s) 300 r.val
  small := by revert s; decide +kernel
  writers := by
    intro w wr eq
    rw [writer wr eq]
    by_cases hs : s = 1
    · subst s; exact .inr ⟨0,by decide,rfl,rfl⟩
    · left; change s.val = 0; omega
  published := by intros; trivial
  serial := by intro i j lt hj; have := (only hj).2; omega
  read := by
    intro r q h
    obtain ⟨rfl,rfl⟩ := only h
    exact ⟨by simp [p,access,time,projected],rfl,trivial⟩
  scope := by intros; trivial

def ops (_ : Entry) : Prehead.Scan := fun _ => none

def scan (s : Fin 2) : Shared p e ((sites s).forward ledger) (ret s 1540) ops where
  cell := .report s
  load _ r := .rd (.report s r false) 8050 r.val
  reads := by simp
  writers := by
    intro r kind w wr eq
    rw [writer wr eq]
    cases kind with
    | false =>
      by_cases hs : s = 1
      · subst s; exact .inr ⟨none,rfl,rfl,rfl⟩
      · have h : s = 0 := by omega
        subst s; exact .inr ⟨none,rfl,rfl,rfl⟩
    | true =>
      by_cases hs : s = 1
      · subst s; exact .inr ⟨some 1,rfl,rfl,rfl⟩
      · left; change s.val = 0; omega
  release := by
    intro r v h
    cases v with
    | none =>
      have count : (group s).count = s.val := by clear h; revert s; decide +kernel
      change p.release (pc s r 0 (4*(group s).count+2+1))
      rw [count]
      simp [pc,p,Nat.add_assoc]
    | some k =>
      change k ∈ ends (traces (offers s r) 0) at h
      have tab : ∀ a i, ends (traces (offers a i) 0) = (if a = 1 then [1] else []) := by
        decide +kernel
      rw [tab] at h
      split at h
      · next hs => subst s; obtain rfl := List.mem_singleton.mp h; trivial
      · contradiction
  cta := by simp

def run (s : Fin 2) : Run ((sites s).forward ledger) (ret s 1540) ops where
  shared := scan s
  ok := ok
  small := by decide +kernel
  valid := by intro x hx; contradiction
  folded := by revert s; decide +kernel
  room := by revert s; decide +kernel
  size := by revert s; decide +kernel
  tail := tail s
  pass := by
    intro r q lt
    obtain ⟨rfl,rfl⟩ := only lt
    change 0 < 1; decide
  transfer := by
    intro r q lt
    obtain ⟨rfl,rfl⟩ := only lt
    exact cross _ _ 400 (by change 300 < 400; decide) (by change 401 < 3000; decide)
  stamp := stamp
  mono := fun h => h

theorem slot (s : Fin 2) (b : Nat) : Cell (run s) (ret s b) where
  issue := rfl
  poll := rfl
  credit := rfl
  typed _ _ := ⟨rfl,fun no => no⟩
  land _ _ := .put (cross _ _ 150 (by change 100 < 150; decide) (by change 151 < 200; decide))
  writersAt q h _ wr eq := .inr ⟨q,h,rfl,writer wr eq⟩

theorem metadata (s : Fin 2) : Metadata (run s) where
  toCell := slot s 1540
  addr := by
    intro r q lt
    obtain ⟨rfl,rfl⟩ := only lt
    rfl

def view (s : Fin 2) (r : Peer) (q b : Nat) (hit : (s,q) ∈ jobs r) :
    Import (run s) r q (.rd (.rd b) 3200 r.val) where
  fence := .ctl 3100 r.val
  issue := .ctl 3150 r.val
  afterMask := by
    obtain ⟨rfl,rfl,rfl⟩ := present hit
    change 3000 < 3100
    decide
  beforeCopy := by change 3100 < 3150; decide
  lookup := ⟨300,3150,3200,3100,true⟩
  observed := rfl
  issued := rfl
  served := rfl
  well := by simp [CommVerify.ProxySnapshot.Lookup.wellFormed]
  refresh := fun _ => Nat.le_refl _
  serial := fun _ co => False.elim co

def stream (s : Fin 2) : Stream (sites s) ledger (ret s 1540) ops where
  x := run s
  metadata := metadata s
  again := again
  fields := 1576
  positive := by decide
  fits := by change 1576 ≤ 1584; decide
  data b := ret s b.val
  cells b := slot s b.val
  reads := by
    intro r q hit b
    obtain ⟨rfl,rfl,rfl⟩ := present hit
    refine ⟨?_,rfl⟩
    change p.access (.rd (.rd b.val) 3200 0) = .read
    simp [p,access,time,projected]
    omega
  proxy r q hit b := view s r q b.val hit
  issuer _ _ _ _ := rfl

def origins : Origins p ledger false where
  m := group
  xs _ := []
  ops _ := ops
  lane := sites
  back s := ret s 1540
  z := stream
  size _ := rfl
  stamp := stamp
  agree _ := rfl
  issue := again.issue
  issued _ := rfl

#assert_proof_axioms origins
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.One
