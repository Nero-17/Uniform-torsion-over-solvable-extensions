import Audit09

namespace Q473Plus.Lie.Primes
open Matrix

/-- A list of actual Rosati pairings bounds the regular discriminant.
The matrix of the involution and the change of Gram matrix are derived
from the given integral basis. -/
theorem audit09_rosati_list_bound
    {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [StarRing R]
    (b : Module.Basis ι ℤ R) (tables : Finset (Matrix ι ι ℤ))
    (listed : (Matrix.of fun i j =>
      LinearMap.trace ℤ R (LinearMap.mul ℤ R (star (b i) * b j))) ∈ tables) :
    (Matrix.of fun i j =>
      LinearMap.trace ℤ R (LinearMap.mul ℤ R (b i * b j))).det.natAbs ≤
      tables.sup (fun G => G.det.natAbs) := by
  classical
  let T : Matrix ι ι ℤ := Matrix.of fun i j =>
    LinearMap.trace ℤ R (LinearMap.mul ℤ R (b i * b j))
  let S : Matrix ι ι ℤ := Matrix.of fun i j => b.repr (star (b j)) i
  have gram : S.transpose * T = Matrix.of fun i j =>
      LinearMap.trace ℤ R (LinearMap.mul ℤ R (star (b i) * b j)) := by
    ext i j
    let F : R →ₗ[ℤ] ℤ := (LinearMap.trace ℤ R).comp
      ((LinearMap.mul ℤ R).comp ((LinearMap.mul ℤ R).flip (b j)))
    have h := congrArg F (b.sum_repr (star (b i)))
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [Matrix.mul_apply]
    exact h
  have disc : (S.transpose * T).det.natAbs = T.det.natAbs :=
    audit09_regular_trace_det b
  change T.det.natAbs ≤ _
  rw [← disc, gram]
  exact Finset.le_sup (f := fun G : Matrix ι ι ℤ => G.det.natAbs) listed

end Q473Plus.Lie.Primes
