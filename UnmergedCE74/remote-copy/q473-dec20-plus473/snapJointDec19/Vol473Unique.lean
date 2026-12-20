import Mathlib

namespace Q473Plus.Cad

theorem pow_path_unique {e : ℕ} (he : 0 < e) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0)
    (hg0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ^ e = g t ^ e)
    (hstart : f 0 = g 0) : f 1 = g 1 := by
  classical
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ContinuousOn (fun t => ‖f t / g t - 1‖) (Set.Icc (0 : ℝ) 1) :=
    ((hf.div hg hg0).sub continuousOn_const).norm
  by_contra hne
  have hlt : ‖f 0 / g 0 - 1‖ < ‖f 1 / g 1 - 1‖ := by
    rw [← hstart, div_self (hf0 0 h0), sub_self, norm_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne ((div_eq_one_iff_eq
      (hg0 1 h1)).mp h)))
  apply (Set.Icc_infinite hlt).not_finite
  apply (((Polynomial.nthRoots e (1 : ℂ)).toFinset.finite_toSet).image
    (fun z : ℂ => ‖z - 1‖)).subset
  intro y hy
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hc hy
  refine ⟨f t / g t, ?_, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots he).mpr (by
    rw [div_pow, hp t ht, div_self (pow_ne_zero e (hg0 t ht))])

end Q473Plus.Cad
