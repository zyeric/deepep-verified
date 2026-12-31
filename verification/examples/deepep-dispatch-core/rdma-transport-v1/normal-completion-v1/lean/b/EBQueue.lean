import EBCache
import EBPrefix

/-! One queue per actual channel and reader. Its traces are canonical
*logical* stamp rows. Batch boundaries and credit caches come from
the control execution, and each supplied historical source is local
to the original channel, receiver and cut. -/
namespace Q1.Progress.Output.Evening.Build
open CommVerify.DeepEP.Normal

variable {B : Launch} (v : Pair.Trace B) (n : Nat) (c d : D) (r : R)

noncomputable def queue : Q :=
  let bs := Walk.batches (v.channel c) d r n
  ⟨Walk.route (Bridge.packets B d c) r bs (Layout.pre B d r c).seed,4,
    Receive.stop (v.channel c) d r n,bs.map Chain.Batch.tail⟩

noncomputable def record : Q.Record :=
  let q := queue v n c d r
  ⟨q, Layout.pre B d r c,List.ofFn (fun j : q.I => q.stamp j)⟩

noncomputable def walk : Chain.Walk :=
  ⟨Walk.batches (v.channel c) d r n,
    ⟨record v n c d r,Reserve.credit (Reserve.rows (v.channel c) d r n)⟩⟩

variable {v n c d r} (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
include cold done

theorem route (c d r) : (queue v n c d r).toRoute.Valid :=
  Walk.validRoute cold done c d r _ (Layout.space B d r c)

theorem extent (c d r) : (queue v n c d r).n = (B.slice c).rows d r := by
  have eq := (route cold done c d r).size.symm
  change _ = (Chain.selected (Bridge.packets B d c) r 0).length +
    (Chain.selected (Bridge.packets B d c) r 1).length at eq
  rw [eq,Layout.count,Layout.count,Input.rows_eq]

theorem size (c d r) : (queue v n c d r).n = taken (v.channel c) d r n :=
  (extent cold done c d r).trans ((done.complete c).windows d r).2.1.symm

variable (reads : Receive.Sources (v.channel c) d n)
include reads

theorem checked (r) : (queue v n c d r).Valid := by
  let u := v.channel c
  have start : u.state 0 = World.initial (B.slice c) := congrFun cold c
  have eq := size cold done c d r
  refine ⟨route cold done c d r,by change 0 < 4;decide,?_,Walk.ordered u d r n,?_⟩
  · intro j
    have lt := Nat.lt_of_lt_of_eq j.isLt eq
    obtain ⟨gt,bound,lim,rest,_⟩ := Receive.partition start lt
    exact ⟨gt,Nat.le_trans bound (Nat.le_of_eq eq.symm),lim,rest,Receive.endpoint start reads lt⟩
  · intro k
    have mem : (queue v n c d r).top k ∈ (Walk.batches u d r n).map Chain.Batch.tail :=
      List.getElem_mem k.isLt
    obtain ⟨b,hb,eqb⟩ := List.mem_map.mp mem
    rw [← eqb,extent cold done]
    exact Walk.upper u d r n b hb

theorem sample (fit : (keys B d r).length * 96 < 2^32) :
    (walk v n c d r).out.check := by
  have h := checked cold done reads r
  have layout := Layout.valid B d r c (q := queue v n c d r) fit rfl rfl rfl (extent cold done c d r)
  have recOk : (record v n c d r).check := by
    refine ⟨⟨h.route.enough,h.route.order,h.route.separate⟩,h.positive,h.partition,h.ordered,h.finite,
      layout.1,by simp [record],?_⟩
    intro j
    have lt : j.val < (queue v n c d r).n := j.isLt
    simp [record,lt]
    rfl
  exact ⟨recOk,layout.2,Reserve.permits (congrFun cold c) reads (size cold done c d r) rfl rfl rfl⟩

theorem walked (fit : (keys B d r).length * 96 < 2^32) :
    (walk v n c d r).Valid (Bridge.packets B d c) r := by
  have good := Walk.spans cold c d r n
  have covers := Walk.track cold done c d r
  exact ⟨sample cold done reads fit,good,covers,rfl,rfl,Walk.token good covers (Layout.pre B d r c).seed⟩

#assert_proof_axioms checked
#assert_proof_axioms walked
#print axioms walked
end Q1.Progress.Output.Evening.Build
