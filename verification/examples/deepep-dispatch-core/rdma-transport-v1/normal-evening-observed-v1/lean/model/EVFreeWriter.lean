import EVRows

/-! Same-address write coverage on the physical graph, with a separate
regularity theorem for every mapped store. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {d : D}

private theorem dataPlane (z : Supplied u fit h done) (d : D) (t : Direct.Stage) :
    Direct.Plane z.source.g.p (z.source.m d) t := by
  have prov := z.source.provider d
  exact prov.memory.layout z.source.g.ok prov.ordered prov.operations t

/-- A mapped write cannot be an initialization, including on the private buffer. -/
theorem imageWriteRegular {i : Event p} {e : z.source.g.E}
    (hit : Channel.Image p z.source i e) (typed : z.source.g.p.access e = .write) :
    ¬ z.source.g.p.initializes e := by
  cases hit with
  | rd a =>
    have invalid := (a.physical z.source).1.read.symm.trans typed
    contradiction
  | wr a =>
    obtain ⟨d,x,t|f⟩ := a
    · exact (dataPlane z d t).regular x.row
    · exact (z.source.provider d).flight.buffer.regular x.row f

/-- The address of a reached data store admits no unmapped noninitial writer. -/
theorem dataWriterCovered (z : Supplied u fit h done) (p : Posting v)
    (x : Visit v d n) (t : Direct.Stage) (w : z.source.g.E)
    (typed : z.source.g.p.access w = .write)
    (addr : z.source.g.p.address w = z.source.g.p.address ((z.source.m d).writer x.row t))
    (regular : ¬ z.source.g.p.initializes w) :
    ∃ j, Channel.Image p z.source j w := by
  have plane := dataPlane z d t
  rcases plane.cover x.row w typed (addr.trans (plane.store x.row)) with init|⟨y,_,eq⟩
  · exact (regular init).elim
  obtain ⟨time,path⟩ := Output.line h.cold y.actual
  let a : Channel.Port v n := ⟨d,⟨y,time,path⟩,.data t⟩
  have image : Channel.Image p z.source (a.wr p) w := by
    rw [eq]
    exact .wr a
  exact ⟨_,image⟩

/-- Applicable directly to the actual reads-from source of every reached
slot or tile read, and also to RDMA and output reads. -/
theorem dataSourceWriters (z : Supplied u fit h done) (p : Posting v)
    (x : Visit v d n) (t : Direct.Stage) :
    let e := z.source.g.x.readsFrom ((z.source.m d).read x.row t)
    (∃ i, Channel.Image p z.source i e) ∧
    ¬ z.source.g.p.initializes e ∧
    (∀ w, z.source.g.p.access w = .write →
      z.source.g.p.address w = z.source.g.p.address e →
      ¬ z.source.g.p.initializes w → ∃ j, Channel.Image p z.source j w) := by
  dsimp only
  rw [(readDevice x t z.source).source]
  let a : Channel.Port v n := ⟨d,x,.data t⟩
  exact ⟨⟨a.wr p,.wr a⟩,(dataPlane z d t).regular x.row,
    dataWriterCovered z p x t⟩

/-- The private-buffer interface deliberately admits extra earlier or later
writers. These two alternatives are kept explicit. -/
theorem workWriterAlternatives (z : Supplied u fit h done) (p : Posting v)
    (x : Visit v d n) (f : F) (w : z.source.g.E)
    (typed : z.source.g.p.access w = .write)
    (addr : z.source.g.p.address w = z.source.g.p.address (z.source.write d x.row f))
    (regular : ¬ z.source.g.p.initializes w) :
    (∃ j, Channel.Image p z.source j w) ∨
      z.source.g.x.coherence w (z.source.write d x.row f) ∨
      z.source.g.x.cause (z.source.read d x.row f) w := by
  have buf := (z.source.provider d).flight.buffer
  rcases buf.cover x.row f w typed (addr.trans (buf.toTile x.row f)) with
    init|⟨y,_,eq⟩|other
  · exact (regular init).elim
  · obtain ⟨time,path⟩ := Output.line h.cold y.actual
    let a : Channel.Port v n := ⟨d,⟨y,time,path⟩,.work f⟩
    have image : Channel.Image p z.source (a.wr p) w := by
      rw [eq]
      exact .wr a
    exact .inl ⟨_,image⟩
  · exact .inr other

#assert_proof_axioms imageWriteRegular
#assert_proof_axioms dataWriterCovered
#assert_proof_axioms dataSourceWriters
#assert_proof_axioms workWriterAlternatives
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
