import Mathlib

namespace CE74

theorem primitive_common_kernel {K ι : Type*} [NormedField K] [Fintype ι]
    (U : Submodule K (ι → K)) (v : ι → K) (hv : v ∈ U) (hne : v ≠ 0) :
    ∃ (w : ι → K) (i : ι), w ∈ U ∧ w i = 1 ∧ (∀ j, ‖w j‖ ≤ 1) ∧
      (∀ x : ι → K, (∃ c : K, x = c • v) ↔ ∃ c : K, x = c • w) ∧
      (∀ c : K, (∀ j, ‖(c • w) j‖ ≤ 1) ↔ ‖c‖ ≤ 1) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    ⟨k, Finset.mem_univ k⟩
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi k (Finset.mem_univ k))
  have hn := norm_pos_iff.mp hp
  let w := (v i)⁻¹ • v
  have hw : w i = 1 := inv_mul_cancel₀ hn
  have hb (j : ι) : ‖w j‖ ≤ 1 := by
    change ‖(v i)⁻¹ * v j‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
    exact hi j (Finset.mem_univ j)
  refine ⟨w, i, U.smul_mem _ hv, hw, hb, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c * v i, ?_⟩
      unfold w
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    · rintro ⟨c, rfl⟩
      exact ⟨c * (v i)⁻¹, smul_smul _ _ _⟩
  · intro c
    constructor
    · intro h
      simpa only [Pi.smul_apply, smul_eq_mul, hw, mul_one] using h i
    · intro h j
      change ‖c * w j‖ ≤ 1
      rw [norm_mul]
      exact mul_le_one₀ h (norm_nonneg _) (hb j)

end CE74
