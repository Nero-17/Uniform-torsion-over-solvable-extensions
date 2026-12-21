import Q473VolumeHyperplaneDiff
open Filter Module
namespace Q473Plus.Cad

theorem hyperplane_quotient_exact
    {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    (mul : U →ₗ[ℂ] V) (res : V →ₗ[ℂ] W)
    (identify : (V ⧸ LinearMap.range mul) ≃ₗ[ℂ] W)
    (compat : ∀ t, identify ((LinearMap.range mul).mkQ t) = res t) :
    LinearMap.range mul = LinearMap.ker res ∧ Function.Surjective res := by
  constructor
  · ext t
    rw [LinearMap.mem_ker, ← compat, ← map_zero identify, identify.injective.eq_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · intro y
    obtain ⟨t, ht⟩ := (LinearMap.range mul).mkQ_surjective (identify.symm y)
    exact ⟨t, by rw [← compat, ht, identify.apply_symm_apply]⟩

theorem hyperplane_quotient_polynomial_chain (r : ℕ)
    (S : ℕ → ℕ → Type) [∀ i k, AddCommGroup (S i k)]
    [∀ i k, Module ℂ (S i k)] [∀ i k, FiniteDimensional ℂ (S i k)]
    (models : ∀ i < r, ∀ᶠ k in atTop,
      ∃ (mul : S i k →ₗ[ℂ] S i (k+1)) (res : S i (k+1) →ₗ[ℂ] S (i+1) (k+1))
        (identify : (S i (k+1) ⧸ LinearMap.range mul) ≃ₗ[ℂ] S (i+1) (k+1)),
        Function.Injective mul ∧ ∀ t, identify ((LinearMap.range mul).mkQ t) = res t)
    (p : ℕ → Polynomial ℝ)
    (hilb : ∀ i ≤ r, ∀ᶠ k in atTop, (finrank ℂ (S i k) : ℝ) = (p i).eval (k : ℝ)) :
    ∀ i < r, ∀ᶠ k : ℕ in atTop, (p i).eval ((k : ℝ)+1) - (p i).eval (k : ℝ) =
      (p (i+1)).eval ((k : ℝ)+1) := by
  refine hyperplane_polynomial_chain r S ?_ p hilb
  intro i hi
  filter_upwards [models i hi] with k hk
  obtain ⟨mul, res, identify, inj, compat⟩ := hk
  exact ⟨mul, res, inj, hyperplane_quotient_exact mul res identify compat⟩

end Q473Plus.Cad

