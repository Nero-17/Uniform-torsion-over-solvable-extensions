import s05_unitary_conditional

namespace Q473.CE74.Unitary1426

open Matrix
open scoped Matrix

variable {R : Type*} [Ring R] [StarRing R]

theorem adjoint4 (G : Matrix (Fin 4) (Fin 4) R) (x y : Fin 4 → R) :
    (∑ i, star ((G *ᵥ x) i) * y i) =
      ∑ j, star (x j) * ((star G *ᵥ y) j) := by
  change _ = ∑ j, star (x j) * ((Gᴴ *ᵥ y) j)
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem trace4 (P Q f U : Matrix (Fin 4) (Fin 4) R)
    (hu : P * U = 1) (hf : star f * star Q * Q * f = star P * P)
    (tr : R →+ ℝ) (x : Fin 4 → R) :
    (∑ i, tr (star (((Q * f * U) *ᵥ x) i) * (((Q * f * U) *ᵥ x) i))) =
      ∑ i, tr (star (x i) * x i) := by
  rw [← map_sum, ← map_sum, adjoint4, Matrix.mulVec_mulVec,
    collision P Q f U hu hf, Matrix.one_mulVec]

end Q473.CE74.Unitary1426
