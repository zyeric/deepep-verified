import ChainPublish
import ChainWitness
import ChainPack
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

namespace Channel
variable {a : Channel}

-- Data path through both projections. NVL stores are decoded from
-- actual target read events, before deriving their values from packing.
structure Flow (a : Channel) (ch : D) (p : a.Packing) where
  c : a.Clock
  timed : ∀ r, c.Timed ch r
  E : D → Type
  graph : ∀ s, a.Plane s (E s)
  land : ∀ s, (graph s).Land ch (p.value s)
  look : ∀ s, (graph s).Look c

namespace Flow
variable {ch : D} {p : a.Packing} (g : a.Flow ch p) (h : a.Valid)

def read (r : Reader) (data : Bool) (s : D) (i : a.T s) : Row :=
  fun b => (g.graph s).x.readValue ((g.graph s).take r data i b)

include h in
theorem mask (r : Reader) (s : D) (i : a.T s) :
    unpack (g.read r false s i) .mask = (get a.p s i).mask := by
  rw [← p.mask s i,unpack,unpack,wordAt,wordAt]
  congr 1
  funext k
  exact ((g.look s).source (g.land s) h r (g.timed r) false i _
    (by simp [needed];omega)).2

include h in
theorem branch (r : Reader) (s : D) (i : a.T s) :
    (unpack (g.read r false s i) .mask).testBit r.val = true ↔
      ∃ j : (a.queue r).I, a.selectedAt r j=(s,i.val) ∧
        ∀ k, a.selectedAt r k=(s,i.val) → k=j := by
  rw [g.mask h]
  constructor
  · intro test
    obtain ⟨j,eq⟩ := ((h.route r).issued s i).mp ⟨i.isLt,test⟩
    exact ⟨j,eq,fun k hk => (h.route r).distinct k j (hk.trans eq.symm)⟩
  · rintro ⟨j,eq,_⟩
    exact (((h.route r).issued s i).mpr ⟨j,eq⟩).2

def payload (r : Reader) (j : (a.queue r).I) : Row :=
  let x := a.selectedAt r j
  g.read r true x.1 ⟨x.2,((h.route r).position j).1⟩

theorem capture (r : Reader) (j : (a.queue r).I) :
    g.payload h r j = p.value (a.selectedAt r j).1 (a.selectedAt r j).2 := by
  funext b
  let u := a.selectedAt r j
  exact ((g.look u.1).source (g.land _) h r (g.timed r) true ⟨u.2,((h.route r).position j).1⟩ b
    ((h.route r).position j).2.1).2

def actual (r : Reader) (v : Q.Values (a.queue r)) : Program (Q.Ev (a.queue r)) Q.Cell Nat :=
  { Q.program (p.input r) v with writeValue := fun z =>
    match z with
    | .put j f => unpack (g.payload h r j) f
    | _ => Q.write (p.input r) v z }

theorem program (r : Reader) (v : Q.Values (a.queue r)) :
    g.actual h r v = Q.program (p.input r) v := by
  have eq : (g.actual h r v).writeValue = Q.write (p.input r) v := by
    funext z
    cases z <;> try rfl
    rename_i j f
    change unpack (g.payload h r j) f = _
    rw [g.capture h]
    exact p.link r j f
  unfold actual at *
  rw [show (fun z : Q.Ev (a.queue r) => match z with
        | .put j f => unpack (g.payload h r j) f
        | _ => Q.write (p.input r) v z) = Q.write (p.input r) v from eq]
  rfl

def Ready (r : Reader) (v : Q.Values (a.queue r)) (e : (a.queue r).Ex) :=
  Q.Tma.EdgesFor (g.c.Handoff ch r e) (g.actual h r v) (p.input r) (Q.Record.valid (h.route r).sample.1)
    (a.path r).out.credit v e

theorem reduce (r : Reader) (v : Q.Values (a.queue r)) (e : (a.queue r).Ex) :
    g.Ready h r v e ↔ Q.Tma.Edges (p.input r) (Q.Record.valid (h.route r).sample.1)
      (a.path r).out.credit v e := by
  unfold Ready
  rw [g.program h,propext (g.c.publish ch r (g.timed r) (Q.Record.valid (h.route r).sample.1) e)]

theorem output {r : Reader} {v : Q.Values (a.queue r)} {e : (a.queue r).Ex}
    (x : g.Ready h r v e) (s : D) (t : Nat) :
    t ∈ selected a.p r s ↔ Q.Correct (p.input r) (a.path r).out.record.p e s t := by
  have check := (h.route r).sample
  have run := (Q.Tma.Edges.localRun ((g.reduce h r v e).mp x)).run check.2.2
  exact ((h.route r).target s t).trans (run.exactly (Q.Record.prefixOK check.1) (p.legal r) s t)

def witness (h : a.Valid) (ch : D) (p : a.Packing) (space : ∀ r, a.spacing r)
    (init : D → Nat → Nat) : a.Flow ch p where
  c := a.serial
  timed r := a.serialTimed ch r (space r)
  E := a.Mem
  graph s := Mem.plane ch (p.value s) (init s) h s
  land s := Mem.land ch (p.value s) (init s) h s
  look s := Mem.look ch (p.value s) (init s) h s

#assert_proof_axioms branch
#assert_proof_axioms output
#assert_proof_axioms witness
end Flow
end Channel
end CommVerify.DeepEP.Normal.Chain
