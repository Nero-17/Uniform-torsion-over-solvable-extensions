import Mathlib

namespace Q473.CE74.PolyCoeff17671
open Polynomial

theorem support_sums {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (S : B) (g : ℕ) :
    let F : K[X] := X * ∏ m ∈ Finset.Icc 2 (2 * g), (((m : K[X]) * X) ^ 2 - 1)
    aeval S F = 0 → F.eval 1 ≠ 0 →
      (∑ n ∈ F.support, F.coeff n • S ^ n = 0) ∧
      (∑ n ∈ F.support, F.coeff n ≠ 0) := by
  intro F hz hn
  constructor
  · simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def, Algebra.smul_def] using hz
  · simpa only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one] using hn

end Q473.CE74.PolyCoeff17671
