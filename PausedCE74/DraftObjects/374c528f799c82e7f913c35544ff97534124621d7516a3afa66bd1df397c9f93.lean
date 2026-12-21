import Mathlib

namespace Q473Plus.Effect.FiniteProof.Lift19
open Polynomial

variable {R Ω : Type*} [CommRing R] [Field Ω]

/-- Specialize the cleared coefficients from primitiveCoefficientData21
on the principal open where the common denominator survives. -/
theorem specializeClearedPrimitive21 (n : ℕ) (a : ℕ → R) (d : R)
    (top : a n = d) (tail : ∀ i, n < i → a i = 0)
    (φ : R →+* Ω) (hd : φ d ≠ 0) :
    ∃ p : Polynomial Ω, p.Monic ∧ p.natDegree = n ∧
      (∀ i, φ d * p.coeff i = φ (a i)) ∧
      ∀ y : Ω, φ d * p.eval y =
        ∑ i ∈ Finset.range (n + 1), φ (a i) * y ^ i := by
  classical
  let p : Polynomial Ω := ∑ i ∈ Finset.range (n + 1), monomial i (φ (a i) / φ d)
  have hc (i : ℕ) : p.coeff i = φ (a i) / φ d := by
    by_cases hi : i < n + 1
    · simp [p, finset_sum_coeff, coeff_monomial, hi]
    · have ht := tail i (by omega)
      simp [p, finset_sum_coeff, coeff_monomial, hi, ht]
  have hn : p.coeff n = 1 := by rw [hc, top, div_self hd]
  have hle : p.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hc, tail i hi, map_zero, zero_div]
  have hdeg : p.natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hn]; exact one_ne_zero))
  refine ⟨p, ?_, hdeg, ?_, ?_⟩
  · change p.coeff p.natDegree = 1
    rw [hdeg, hn]
  · intro i
    rw [hc, mul_comm, div_mul_cancel₀ _ hd]
  · intro y
    simp only [p, eval_finsetSum, eval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_comm (φ d), div_mul_cancel₀ _ hd]

end Q473Plus.Effect.FiniteProof.Lift19

