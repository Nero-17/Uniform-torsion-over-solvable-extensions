import Q473VolumeChartFraction

open Module
namespace Q473Plus.Cad

theorem volume_kernel_chart {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra ℂ R] [Algebra ℂ F] [Algebra R F] [IsScalarTower ℂ R F]
    [IsFractionRing R F] (coord : I → R)
    (span : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (S : ℕ → Submodule ℂ F) [∀ j, FiniteDimensional ℂ (S j)]
    (mul : ∀ m n, ∀ x ∈ S m, ∀ y ∈ S n, x * y ∈ S (m+n))
    (W : ℕ → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)] (res : ∀ j, S j →ₗ[ℂ] W j)
    (r : ℕ) (growth : ∀ B : ℝ, ∀ N : ℕ, ∃ j ≥ N, 0 < j ∧
      B < (finrank ℂ (S j) : ℝ) / (j : ℝ)^r)
    (B : ℝ) (M : ℕ) (bd : ∀ j ≥ M, (finrank ℂ (W j) : ℝ) ≤ B * (j : ℝ)^r)
    (denom : F) (hne : denom ≠ 0) (numerator : I → F)
    (chart : ∀ i, algebraMap R F (coord i) = numerator i / denom)
    (multiply : ∀ j, LinearMap.ker (res j) → I → S j)
    (generic : ∀ j h i, (multiply j h i).val * denom = numerator i * h.val.val)
    (N : ℕ) :
    ∃ j ≥ N, 0 < j ∧ ∃ h : S j, h ≠ 0 ∧ res j h = 0 ∧
      IntermediateField.adjoin ℂ (Set.range fun t : S j => t.val / h.val) = ⊤ ∧
      ∀ x : F, ∃ n : ℕ, 0 < n ∧ ∃ a ∈ S n, ∃ b ∈ S n, b ≠ 0 ∧ x = a / b := by
  obtain ⟨j, hj, hpos, hgrowth⟩ := growth B (max N M)
  have dim : finrank ℂ (W j) < finrank ℂ (S j) := by
    have hlt := lt_of_le_of_lt (bd j (by omega))
      ((lt_div_iff₀ (by positivity : 0 < (j : ℝ)^r)).mp hgrowth)
    exact_mod_cast hlt
  have nonzero : ∃ h : S j, h ≠ 0 ∧ res j h = 0 := by
    by_contra! no
    have inj : Function.Injective (res j) := by
      intro x y e
      by_contra hxy
      exact no (x-y) (sub_ne_zero.mpr hxy) (by rw [map_sub, e, sub_self])
    exact (not_le_of_gt dim) (LinearMap.finrank_le_finrank_of_injective inj)
  obtain ⟨h, hn, hz⟩ := nonzero
  have hn' : h.val ≠ 0 := fun e => hn (Subtype.ext e)
  have gen := volume_chart_fraction coord span (S j) h.val (by
    intro i
    refine ⟨multiply j ⟨h, LinearMap.mem_ker.mpr hz⟩ i, ?_⟩
    rw [chart i]
    exact (div_eq_div_iff hne hn').mpr (generic j ⟨h, LinearMap.mem_ker.mpr hz⟩ i).symm)
  exact ⟨j, by omega, hpos, h, hn, hz, gen, volume_single_ratio S mul j hpos h.val h.property hn' gen⟩

end Q473Plus.Cad
