import Legendre473GlueBase

noncomputable section
open MvPolynomial
namespace Q473.Legendre473

private theorem scaled_bezout (f a b : MvPolynomial (Fin 2) ℚ)
    (h : -(2 * a) * f + -(2 * b) * pderiv 0 f +
        (a * X 1) * pderiv 1 f = 72) :
    ∃ r s t : MvPolynomial (Fin 2) ℚ,
      r * f + s * pderiv 0 f + t * pderiv 1 f = 1 := by
  refine ⟨C (1 / 72 : ℚ) * -(2 * a), C (1 / 72 : ℚ) * -(2 * b),
    C (1 / 72 : ℚ) * (a * X 1), ?_⟩
  rw [mul_assoc, mul_assoc (C _) (-(2 * b)), mul_assoc (C _) (_ * X 1),
    ← mul_add, ← mul_add, h]
  have h72 : (72 : MvPolynomial (Fin 2) ℚ) = C (72 : ℚ) := by
    symm
    exact map_ofNat C 72
  rw [h72, ← map_mul]
  norm_num

theorem equation_bezout (i : Bool) :
    ∃ r s t : MvPolynomial (Fin 2) ℚ,
      r * equation i + s * pderiv 0 (equation i) + t * pderiv 1 (equation i) = 1 := by
  have h3 (j : Fin 2) : pderiv j (3 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [show (3 : MvPolynomial (Fin 2) ℚ) = 1 + 1 + 1 by ring,
      map_add, map_add, pderiv_one, zero_add, zero_add]
  cases i
  · apply scaled_bezout _ (76 - 42 * X 0) (14 * X 0 ^ 2 - 44 * X 0 + 12)
    norm_num [equation, pow_two, pderiv_mul, Pi.single_apply, pderiv_one, h3]
    <;> ring
  · apply scaled_bezout _ (684 - 1134 * X 0) (378 * X 0 ^ 2 - 396 * X 0 + 36)
    norm_num [equation, pow_two, pderiv_mul, Pi.single_apply, pderiv_one, h3]
    <;> ring

end Q473.Legendre473
