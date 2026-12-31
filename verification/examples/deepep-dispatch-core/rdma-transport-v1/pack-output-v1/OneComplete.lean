import OnePack
import PackClose

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot



namespace One
open Prehead Pack

def remaining : Masks frame where
  read l _ i := .rd (.nvl (1540+i.val)) 5000 l.val
  access l _ _ b := {
    read := by simp [p,access,time,projected]; omega
    addr := rfl
    arrive := cross _ _ 4900 (by change 4800 < 4900; decide) (by change 4901 < 5000; decide)
    leave := fun _ _ _ _ => cross _ _ 6200 (by change 5000 < 6200; decide) (by change 6201 < 6300; decide)
  }

def scalars : Scalars flow where
  addr row b := .scalar row b.val
  inject := by intro i j b c eq; obtain ⟨h,k⟩ := Addr.scalar.inj eq; exact ⟨h,Fin.ext k⟩
  write j b := .w (.scalar (frame.row j) b.val)
  read row b := .rd (.scalar row b.val) 8500 0
  wr _ _ _ := ⟨rfl,fun no => no,rfl⟩
  exit b := .ctl 8200 b.val
  leaves := by intros; change 5850 < 8200; decide
  kernel := by intros; change 8200 < 8300; decide
  rd _ _ b := ⟨by simp [p,access,time,projected,frame],rfl,by change 8400 < 8500; decide,by change 8500 < 8600; decide⟩
  owners j h b _ wr eq := .inr (.inr ⟨j,h,b,writer wr eq⟩)

def ordinary : Ordinary flow where
  masks := remaining
  dst := 0
  count := 2
  size := by decide
  load _ k w i := .rd (.nvl (top k i w).val) 5750 k.val
  out := scalars
  access _ _ k w b := {
    read := by cases w <;> simp [p,access,time,projected,top] <;> omega
    addr := rfl
    arrive := cross _ _ 4900 (by change 4800 < 4900; decide) (by change 4901 < 5750; decide)
    leave := fun _ _ _ _ => cross _ _ 6200 (by change 5750 < 6200; decide) (by change 6201 < 6300; decide)
  }
  afterPost _ _ _ _ _ := cross _ _ 5710 (by change 5700 < 5710; decide) (by change 5711 < 5750; decide)
  writeBack _ _ _ _ _ := ⟨by change 5750 < 5850; decide,by change 5750 < 5850; decide⟩
  metadata := by
    intro j hj
    rw [first hj]
    intro b
    refine ⟨by change 5000 < 5850; decide,by change 5000 < 5850; decide,?_⟩
    revert b
    decide +kernel
  transform := by
    intro j hj
    rw [first hj]
    decide +kernel

theorem witness : ordinary.Complete sender := ordinary.close sender api

theorem exhibited :
    ledger.jobs 0 = [(1,0)] ∧ ordinary.Complete sender ∧
    (∀ b : Fin 1536, e.readValue (snapshot.read 0 b) = b.val%256) ∧
    (∀ k : Fin 4, ordinary.pair sender 0 k) ∧
    (∀ k w b, e.cause (flow.post 0) (ordinary.load 0 k w b) ∧
      e.cause (ordinary.load 0 k w b) (channel.queue.ack 1)) := by
  have hj : 0 < (ledger.jobs 0).length := by decide +kernel
  refine ⟨rfl,witness,?_,witness.topk 0 hj,?_⟩
  · intro b
    refine (witness.core.payload 0 hj b).1.trans ?_
    change input b.val = _
    simp [input,b.isLt]
  · intro k w b
    obtain ⟨read,post⟩ := witness.late 0 hj k w b
    exact ⟨post,read.safe.1 1 (by decide) rfl (by decide +kernel)⟩

theorem coversNVL {u : E} {b : Nat} (rd : p.access u = .read)
    (eq : p.address u = .nvl b) : ordinary.Use 0 u := by
  cases u with
  | rd a t l =>
    change a = .nvl b at eq
    subst a
    have pr : projected (.nvl b) t l = true := by
      simp [p,access] at rd
      exact rd.2
    simp only [projected,decide_eq_true_eq] at pr
    rcases pr with ⟨lt,rfl,rfl⟩ | ⟨lo,hi,rfl,hl⟩ | ⟨lo,hi,rfl,rfl⟩
    · exact .xByte ⟨b,lt⟩
    · by_cases h : b < 1540
      · have hh := Pack.Ordinary.Use.rank (o:=ordinary) (j:=0) ⟨l,hl⟩ ⟨b-1536,by omega⟩
        change ordinary.Use 0 (.rd (.nvl (1536+(b-1536))) 5000 l) at hh
        rwa [Nat.add_sub_cancel' lo] at hh
      · have hh := Pack.Ordinary.Use.maskByte (o:=ordinary) (j:=0) ⟨l,hl⟩ ⟨b-1540,by omega⟩
        change ordinary.Use 0 (.rd (.nvl (1540+(b-1540))) 5000 l) at hh
        rwa [Nat.add_sub_cancel' (by omega : 1540 ≤ b)] at hh
    · let k : Fin 4 := ⟨(b-1544)%16/4,by omega⟩
      let i : Fin 4 := ⟨(b-1544)%4,by omega⟩
      let w := decide (1560 ≤ b)
      have hh := Pack.Ordinary.Use.field (o:=ordinary) (j:=0) k w i
      change ordinary.Use 0 (.rd (.nvl (top k i w).val) 5750 k.val) at hh
      have pos : (top k i w).val = b := by
        simp [top,k,i,w]
        split <;> omega
      rwa [pos] at hh
  | _ => contradiction

theorem everyNVL {u : E} {b : Nat} (rd : p.access u = .read)
    (eq : p.address u = .nvl b) : e.cause u (channel.queue.ack 1) :=
  (witness.retired 0 (by decide +kernel) u (coversNVL rd eq)).1 1 (by decide) rfl (by decide +kernel)

-- Padding belongs to the inbound transaction although its value is
-- not part of the materialized row. The other seven peers only inspect.
theorem coversRDMA {u : E} {b : Nat} (rd : p.access u = .read)
    (eq : p.address u = .rd b) :
    (∃ r : Peer, b = 1540 ∧ u = pc 1 r 0 2) ∨
    ∃ i : Fin ledger.bytes, i.val = b ∧ u = ledger.service 1 0 0 i ∧
      e.cause u (ledger.tx 0 0) := by
  cases u with
  | rd a t l =>
    change a = .rd b at eq
    subst a
    have pr : projected (.rd b) t l = true := by
      simp [p,access] at rd
      exact rd.2
    simp only [projected,decide_eq_true_eq] at pr
    rcases pr with ⟨rfl,rfl,hl⟩ | ⟨lt,rfl,rfl⟩
    · exact .inl ⟨⟨l,hl⟩,rfl,rfl⟩
    · exact .inr ⟨⟨b,lt⟩,rfl,rfl,by change 3200 < 3400; decide⟩
  | _ => contradiction

theorem noLate {u : E} {b : Nat} (rd : p.access u = .read) (eq : p.address u = .nvl b) :
    stamp u ≤ 5750 ∧ e.cause u (channel.queue.ack 1) := by
  refine ⟨?_,everyNVL rd eq⟩
  cases coversNVL rd eq with
  | xByte => change 5300 ≤ 5750; decide
  | rank => change 5000 ≤ 5750; decide
  | maskByte => change 5000 ≤ 5750; decide
  | field => exact Nat.le_refl _

#assert_proof_axioms noLate
#assert_proof_axioms coversRDMA
#assert_proof_axioms everyNVL

#assert_proof_axioms ordinary
#assert_proof_axioms exhibited
end One
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
