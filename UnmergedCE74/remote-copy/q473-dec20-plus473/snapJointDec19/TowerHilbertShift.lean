import TowerExactHilbert
open Polynomial
namespace Q473Plus.Cad
theorem tower_hilbert_shift (p : Polynomial ℝ) (r : ℕ)
    (hp : p.natDegree ≤ r + 1) :
    (p.comp (X - 1)).natDegree ≤ r + 1 ∧
    (p.comp (X - 1)).coeff (r + 1) = p.coeff (r + 1) := by
  have hd : (X - 1 : Polynomial ℝ).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ℝ)
  have hl : (X - 1 : Polynomial ℝ).leadingCoeff = 1 := by
    simpa using leadingCoeff_X_sub_C (1 : ℝ)
  have he : (p.comp (X - 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, hd, mul_one]
  refine ⟨he.trans_le hp, ?_⟩
  rcases hp.eq_or_lt with h | h
  · calc
      _ = (p.comp (X - 1)).leadingCoeff := by
        exact (congrArg (p.comp (X - 1)).coeff (he.trans h).symm).trans coeff_natDegree
      _ = p.leadingCoeff := by
        rw [leadingCoeff_comp (show (X - 1 : Polynomial ℝ).natDegree ≠ 0 by omega),
          hl, one_pow, mul_one]
      _ = _ := by rw [← h, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt h),
      coeff_eq_zero_of_natDegree_lt h]
end Q473Plus.Cad
