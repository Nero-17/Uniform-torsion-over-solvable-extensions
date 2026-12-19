import Q473Plus.Effect.QuerySubst
import Q473Plus.Effect.MatrixTest
namespace Q473Plus.Effect.Atlas
open MvPolynomial Matrix
variable {R I J K : Type} [Field K] {m n : ℕ}

theorem Formula.poly_substitute (c : R → K) (f : I → Formula R J) (p : Formula R I) :
    (p.substitute f).poly c = aeval (fun i => (f i).poly c) (p.poly c) := by
  induction p <;> simp_all [substitute,poly]

theorem matrixSum_poly (c : R → K) (one : R) (t : Fin n → Formula R I) :
    (matrixSum one t).poly c = ∑ i, (t i).poly c := by
  induction n with
  | zero => simp [matrixSum,Formula.poly]
  | succ n ih => rw [matrixSum,Formula.poly,ih,Fin.sum_univ_succ]; rfl

def Formula.matrixSubstitute (one : R) (A : Matrix I (Fin n) R) (p : Formula R I) :
    Formula R (Fin n) :=
  p.substitute fun i => matrixSum one fun j => .mul (.coeff (A i j)) (.var j)

theorem Formula.poly_matrixSubstitute (c : R → K) (one : R) (A : Matrix I (Fin n) R)
    (p : Formula R I) :
    (p.matrixSubstitute one A).poly c =
      aeval (fun i => ∑ j, C (c (A i j)) * X j) (p.poly c) := by
  simp only [matrixSubstitute,poly_substitute,matrixSum_poly,poly]

theorem Formula.eval_matrixSubstitute {Ω : Type} [Field Ω] [Algebra K Ω]
    (c : R → K) (one : R) (A : Matrix I (Fin n) R) (p : Formula R I) (z : Fin n → Ω) :
    aeval z ((p.matrixSubstitute one A).poly c) =
      aeval ((A.map (algebraMap K Ω ∘ c)) *ᵥ z) (p.poly c) := by
  simp only [matrixSubstitute,eval_substitute,matrixSum_spec,poly,map_mul,aeval_C,aeval_X]
  rfl

theorem Formula.poly_matrixSubstitute_id (A : Matrix (Fin m) (Fin n) K)
    (p : Formula K (Fin m)) :
    (p.matrixSubstitute 1 A).poly id =
      aeval (fun i => ∑ j, C (A i j) * X j) (p.poly id) :=
  poly_matrixSubstitute id 1 A p

end Q473Plus.Effect.Atlas
