import ODPartition
import ODPositions

/-!
The two directions use row enumeration and a single local field equation.
The only list of received entries is the expansion of the supplied rows.
-/
namespace Q1.OccurrenceDelivery.DeliveryProof
variable {b : Batch} {l : Layout} {rows : List Row} {r : Row} {w : Wire}
  {p : Tok} {k : Pos} {x : Entry}

theorem rowInBatch (obs : RowsOK b l rows) (hr : r ∈ rows) : InBatch b r.tok :=
  ((obs.keys r.dst r.tok).mp (List.mem_map.mpr ⟨r,hr,rfl⟩)).1

/-- A reader that does not own this particular expert sees padding here,
    even when it received the row for a different position. -/
theorem padding (obs : RowsOK b l rows) (hr : r ∈ rows)
    (out : ¬ Owns l r.dst (b.idx r.tok k)) :
    r.idx k = -1 ∧ r.weightBits k = 0 ∧ r.atPos k = none := by
  have eq := obs.fields r hr k
  rw [expected,ite_eq_right out] at eq
  obtain ⟨idx,weight⟩ := Prod.mk.inj eq
  refine ⟨idx,weight,?_⟩
  rw [Row.atPos,idx,ite_eq_right (by decide : ¬ (0 : Int) ≤ -1)]

theorem invalidPadding (route : Routing b l) (obs : RowsOK b l rows) (hr : r ∈ rows)
    (sentinel : b.idx r.tok k = invalid) :
    r.idx k = -1 ∧ r.weightBits k = 0 ∧ r.atPos k = none := by
  apply padding obs hr
  rw [sentinel]
  exact Partition.no_invalid route.fits r.dst

/-- A selected position is observed with its exact local index and raw
    weight bits. In particular a zero weight still emits an entry. -/
theorem present (route : Routing b l) (obs : RowsOK b l rows) (hr : r ∈ rows)
    (hit : Owns l r.dst (b.idx r.tok k)) :
    r.atPos k = some (encode l (atInput b r.tok k)) := by
  have eq := obs.fields r hr k
  rw [expected,ite_eq_left hit] at eq
  obtain ⟨idx,weight⟩ := Prod.mk.inj eq
  have dst := ((Partition.owns_iff route (rowInBatch obs hr)).mp hit).2
  rw [Row.atPos,idx,weight,ite_eq_left (Int.natCast_nonneg _),dst]
  rfl

/-- Recover the exact input of a particular emitted field without using a
    list permutation or an inverse lookup table. -/
theorem origin (route : Routing b l) (obs : RowsOK b l rows) (hr : r ∈ rows)
    (read : r.atPos k = some w) :
    atInput b r.tok k ∈ sent b ∧ encode l (atInput b r.tok k) = w := by
  by_cases hit : Owns l r.dst (b.idx r.tok k)
  · have live := rowInBatch obs hr
    have valid := ((Partition.owns_iff route live).mp hit).1
    exact ⟨Partition.mem_sent.mpr ⟨live,valid,rfl,rfl⟩,
      Option.some.inj ((present route obs hr hit).symm.trans read)⟩
  · rw [(padding obs hr hit).2.2] at read
    contradiction

/-- The owner of this valid input forces a particular key to occur in
    the supplied row enumeration. Its own position is retained there. -/
theorem locate (route : Routing b l) (obs : RowsOK b l rows) (hx : x ∈ sent b) :
    ∃ a ∈ rows, a.key = (owner l x.expert,x.tok) ∧
      a.atPos x.pos = some (encode l x) := by
  obtain ⟨live,valid,expert,weight⟩ := Partition.mem_sent.mp hx
  have hit : Owns l (owner l x.expert) (b.idx x.tok x.pos) := by
    rw [expert]
    exact Partition.hit route live valid
  have chosen : Chosen b l (owner l x.expert) x.tok := ⟨live,x.pos,hit⟩
  obtain ⟨a,member,key⟩ := List.mem_map.mp ((obs.keys _ _).mpr chosen)
  have dst : a.dst = owner l x.expert := congrArg Prod.fst key
  have tok : a.tok = x.tok := congrArg Prod.snd key
  have actual : Owns l a.dst (b.idx a.tok x.pos) := by rw [dst,tok]; exact hit
  refine ⟨a,member,key,?_⟩
  have same : atInput b a.tok x.pos = x := by
    rw [tok,atInput,← expert,← weight]
  rw [present route obs member actual,same]

theorem correspondence (route : Routing b l) (obs : RowsOK b l rows) (w : Wire) :
    w ∈ received rows ↔ w ∈ (sent b).map (encode l) := by
  constructor
  · intro member
    obtain ⟨row,hr,emitted⟩ := List.mem_flatMap.mp member
    obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp emitted
    exact List.mem_map.mpr ⟨atInput b row.tok k,origin route obs hr hit⟩
  · intro member
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp member
    obtain ⟨row,hr,_,hit⟩ := locate route obs ha
    exact List.mem_flatMap.mpr ⟨row,hr,List.mem_filterMap.mpr
      ⟨a.pos,List.mem_finRange _,hit⟩⟩

theorem tagged (route : Routing b l) (obs : RowsOK b l rows) :
    (received rows).Perm ((sent b).map (encode l)) :=
  ListProofs.indexed readSlot (readOnce obs.once) (encodedOnce b l) (correspondence route obs)

end Q1.OccurrenceDelivery.DeliveryProof
