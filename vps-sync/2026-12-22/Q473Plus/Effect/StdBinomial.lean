import Mathlib

namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial

noncomputable def binPoly (b j : ℕ) : Polynomial ℚ :=
  C (j.factorial : ℚ)⁻¹ * ∏ i ∈ Finset.range j, (X + C ((i : ℚ) + 1 - b))

private theorem binPoly_product (b j : ℕ) :
    (∏ i ∈ Finset.range j, (X + C ((i : ℚ) + 1 - b))).Monic ∧
    (∏ i ∈ Finset.range j, (X + C ((i : ℚ) + 1 - b))).natDegree = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ]
    refine ⟨ih.1.mul (monic_X_add_C _),?_⟩
    rw [natDegree_mul ih.1.ne_zero (monic_X_add_C _).ne_zero,ih.2,natDegree_X_add_C]

theorem binPoly_degree (b j : ℕ) : (binPoly b j).natDegree ≤ j := by
  unfold binPoly
  exact natDegree_mul_le.trans (by rw [natDegree_C,(binPoly_product b j).2,zero_add])

theorem binPoly_top (b j : ℕ) : (binPoly b j).coeff j = (j.factorial : ℚ)⁻¹ := by
  obtain ⟨hm,hd⟩ := binPoly_product b j
  have hc := hm.coeff_natDegree
  rw [hd] at hc
  rw [binPoly,coeff_C_mul,hc,mul_one]

end Q473Plus.Effect.RankTables.StandardChart

