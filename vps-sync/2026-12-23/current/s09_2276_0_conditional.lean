import Mathlib
namespace Q473.CE74.Gram2276
open Matrix
variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  [AddCommGroup M] [Module R M]

theorem gram_expansion (B : M →ₗ[R] M →ₗ[R] R) (outer inner : ι → M)
    (P : Matrix ι ι R) (h : ∀ i, inner i = ∑ k, P k i • outer k) :
    Matrix.of (fun i j => B (inner i) (inner j)) =
      Pᵀ * Matrix.of (fun i j => B (outer i) (outer j)) * P := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h j, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul, h i, map_sum, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem determinant_bound (outer inner P : Matrix ι ι R)
    (h : inner = Pᵀ * outer * P)
    (v : R → ℕ) (vm : ∀ x y, x*y ≠ 0 → v (x*y) = v x + v y)
    (hn : inner.det ≠ 0) (a : ℕ) (ha : v inner.det ≤ a) :
    2 * v P.det ≤ a := by
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hn ha
  have h1 : P.det * outer.det ≠ 0 := fun he => hn (by rw [he, zero_mul])
  rw [vm _ _ hn, vm _ _ h1] at ha
  omega
end Q473.CE74.Gram2276
#print axioms Q473.CE74.Gram2276.gram_expansion
#print axioms Q473.CE74.Gram2276.determinant_bound