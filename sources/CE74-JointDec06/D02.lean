import Mathlib

namespace Q473Plus.Lie.Nearby

theorem noGapRatioD02 (r : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (minima : ℕ → ℝ) (positive : ∀ i < r, 0 < minima i)
    (ordered : Monotone minima)
    (step : ∀ i, i + 1 < r → minima (i + 1) ≤ M * minima i)
    (i j : Fin r) :
    M * minima j ≤ M ^ r * minima i := by
  have hm : 0 ≤ M := by linarith
  have chain : ∀ k < r, minima k ≤ M ^ k * minima i := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using ordered (Nat.zero_le i.val)
    | succ k ih =>
      intro hk
      calc
        _ ≤ M * minima k := step k hk
        _ ≤ M * (M ^ k * minima i) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hm
        _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ M * (M ^ j.val * minima i) :=
      mul_le_mul_of_nonneg_left (chain j.val j.isLt) hm
    _ = M ^ (j.val + 1) * minima i := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hM j.isLt) (positive i.val i.isLt).le

theorem noGapBoundsD02 (r index : ℕ) (M volume coefficient : ℝ)
    (hM : 1 ≤ M) (hv : 0 < volume)
    (minima : ℕ → ℝ) (positive : ∀ i < r, 0 < minima i)
    (ordered : Monotone minima)
    (step : ∀ i, i + 1 < r → minima (i + 1) ≤ M * minima i)
    (i j : Fin r)
    (hadamard : index * volume ≤ ∏ k : Fin r, minima k)
    (minkowski : (∏ k : Fin r, minima k) ≤ (r : ℝ) ^ r * volume)
    (cramer : |coefficient| * volume ≤ M * minima j *
      ∏ k ∈ Finset.univ.erase i, minima (k : Fin r)) :
    index ≤ r ^ r ∧ |coefficient| ≤ (r : ℝ) ^ r * M ^ r := by
  constructor
  · have bound := le_of_mul_le_mul_right (hadamard.trans minkowski) hv
    exact_mod_cast bound
  · apply le_of_mul_le_mul_right _ hv
    refine cramer.trans ?_
    have rest : 0 ≤ ∏ k ∈ Finset.univ.erase i, minima (k : Fin r) :=
      Finset.prod_nonneg fun k _ => (positive k.val k.isLt).le
    refine (mul_le_mul_of_nonneg_right
      (noGapRatioD02 r M hM minima positive ordered step i j) rest).trans ?_
    rw [mul_assoc, Finset.mul_prod_erase _ (fun k : Fin r => minima k.val)
      (Finset.mem_univ i)]
    have hm : 0 ≤ M := by linarith
    exact (mul_le_mul_of_nonneg_left minkowski (pow_nonneg hm r)).trans_eq
      (by ring)

end Q473Plus.Lie.Nearby
