import BCosted

namespace Q1.Progress.Native.Joint.Potential

def tickets (a : Input) := total (fun d => a.total d 0 + a.total d 1)
def returns (a : Input) := total (fun d => total (a.rows d))

theorem eight (k b : Nat) (f : R → Nat) :
    total (fun r => k + b * f r) = 8*k + b*total f := by
  have sum (xs : List R) :
      (xs.map (fun r => k + b * f r)).sum = xs.length*k + b*(xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons i rest ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,List.map_cons,List.sum_cons,
        Nat.add_mul,Nat.mul_add,ih]
      simp only [Nat.one_mul]
      omega
  simpa only [total,List.length_finRange] using sum (List.finRange 8)

theorem domainSize (a : Input) (d : D) :
    domain (cap a) d = 9 + 21*(a.total d 0 + a.total d 1) + 3 * total (a.rows d) := by
  have formula : (fun r => row ((cap a).port d r)) =
      (fun r => (2*(a.total d 0 + a.total d 1)+1) + 3 * a.rows d r) := by
    funext r
    simp only [cap,row,bit,ite_true]
    omega
  rw [domain,formula,eight,twoEntries]
  simp only [cap,bit,ite_true,wire]
  omega

theorem size (a : Input) : limit a = 20 + 21 * tickets a + 3 * returns a := by
  simp only [limit,score,tickets,returns,twoEntries,domainSize]
  simp only [cap,bit,ite_true]
  omega

#assert_proof_axioms eight
#assert_proof_axioms domainSize
#assert_proof_axioms size
end Q1.Progress.Native.Joint.Potential
