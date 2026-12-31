import BPotential

/-! An input-only ceiling. At a completed cut the only slack is twice
the number of tickets not returned as credits. This is allowed by the
four-slot window. No final gratuitous grant is assumed. -/
namespace Q1.Progress.Native.Joint.Potential
variable {a : Input} {u : Run a} {n : Nat} {x : Cut}

def cap (a : Input) : Cut :=
  ⟨fun _ => true,fun d s => let t := a.total d s; ⟨t,t,t,t,t⟩,
    fun d r => let t := a.rows d r; ⟨a.total d,a.total d 0 + a.total d 1,true,t,t,t⟩,
    fun _ => true⟩

def limit (a : Input) := score (cap a)

def remaining (a : Input) (x : Cut) (d : D) (s : S) :=
  a.total d s - (x.link d s).applied

def excess (a : Input) (x : Cut) := total (fun d => total (remaining a x d))

theorem twoEntries (f : Fin 2 → Nat) : total f = f 0 + f 1 := by
  rw [total,show List.finRange 2 = [0,1] by decide]
  simp

theorem linked (u : Run a) (n : Nat) (d s) : ((u.cut n).link d s).issued ≤ a.total d s := by
  obtain ⟨_,i,r,b,g,l,k,t,_⟩ := chain (u.reached n) d 0 s
  exact Nat.le_trans i (Nat.le_trans r (Nat.le_trans b
    (Nat.le_trans g (Nat.le_trans l (Nat.le_trans k t)))))

theorem portFull (done : Complete a x) (d r) : x.port d r = (cap a).port d r := by
  have reports := done.reports d r
  have posted := done.posted d r
  have retired := done.retired d r
  obtain ⟨t,b,h⟩ := done.windows d r
  rw [Port.seen,reports,reports] at posted
  have ext (z : Port) (rep : z.report = a.total d)
      (count : z.postedInputs = a.total d 0 + a.total d 1) (flag : z.retired = true)
      (tail : z.tail = a.rows d r) (received : z.done = a.rows d r)
      (head : z.head = a.rows d r) : z = (cap a).port d r := by
    cases z
    simp only [cap,Port.mk.injEq]
    exact ⟨rep,count,flag,tail,received,head⟩
  exact ext _ (funext reports) posted retired t b h

theorem linkFull (done : Complete a (u.cut n)) (d s) :
    wire ((u.cut n).link d s) + 2 * remaining a (u.cut n) d s = wire ((cap a).link d s) ∧
    remaining a (u.cut n) d s ≤ 4 := by
  obtain ⟨ready,sent,published,paid,room⟩ := done.links d s
  have hi := linked u n d s
  simp only [wire,remaining,cap]
  omega

theorem domainFull (done : Complete a (u.cut n)) (d) :
    domain (u.cut n) d + 2 * total (remaining a (u.cut n) d) = domain (cap a) d ∧
    total (remaining a (u.cut n) d) ≤ 8 := by
  have lhs := linkFull done d 0
  have rhs := linkFull done d 1
  have equal : (u.cut n).port d = (cap a).port d := funext (portFull done d)
  have exitEq : (u.cut n).exited d = (cap a).exited d := done.exited d
  simp only [domain,equal,exitEq,twoEntries]
  omega

theorem finalScore (done : Complete a (u.cut n)) :
    score (u.cut n) + 2 * excess a (u.cut n) = limit a ∧ excess a (u.cut n) ≤ 16 := by
  have lhs := domainFull done 0
  have rhs := domainFull done 1
  have eq : (u.cut n).joined = (cap a).joined := funext done.joined
  simp only [score,limit,excess,eq,twoEntries] at *
  omega

#assert_proof_axioms twoEntries
#assert_proof_axioms linked
#assert_proof_axioms portFull
#assert_proof_axioms linkFull
#assert_proof_axioms domainFull
#assert_proof_axioms finalScore
end Q1.Progress.Native.Joint.Potential
