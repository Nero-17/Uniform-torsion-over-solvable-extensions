import Mathlib
open Filter Module
open scoped ENNReal Topology
namespace Q473Plus.Volume.Squeeze2520

theorem projection_bounds {A P B V : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ P]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {d : ℕ} (lower : (Fin d → A) →ₗ[ℂ] P) (upper : P →ₗ[ℂ] (Fin d → B))
    (hl : Function.Injective lower) (hu : Function.Injective upper)
    (projection : V ≃ₗ[ℂ] P) :
    d * finrank ℂ A ≤ finrank ℂ V ∧ finrank ℂ V ≤ d * finrank ℂ B := by
  rw [projection.finrank_eq]
  constructor
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hl
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hu

theorem volume (d : ℕ) (base pull minus plus lo hi : ℕ → ℝ≥0∞)
    (lower : ∀ᶠ n in atTop, d * minus n ≤ pull n)
    (upper : ∀ᶠ n in atTop, pull n ≤ d * plus n)
    (below : ∀ᶠ n in atTop, base n ≤ minus n + lo n)
    (above : ∀ᶠ n in atTop, plus n ≤ base n + hi n)
    (hlo : Tendsto lo atTop (𝓝 0)) (hhi : Tendsto hi atTop (𝓝 0)) :
    limsup pull atTop = d * limsup base atTop := by
  have hm : limsup base atTop ≤ limsup minus atTop := by
    rw [← ENNReal.limsup_add_of_right_tendsto_zero hlo minus]
    exact limsup_le_limsup below
  have hp : limsup plus atTop ≤ limsup base atTop := by
    rw [← ENNReal.limsup_add_of_right_tendsto_zero hhi base]
    exact limsup_le_limsup above
  have hd : (d : ℝ≥0∞) ≠ ⊤ := by simp
  apply le_antisymm
  · calc
      _ ≤ limsup (fun n => (d : ℝ≥0∞) * plus n) atTop := limsup_le_limsup upper
      _ = _ := ENNReal.limsup_const_mul_of_ne_top hd
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (d : ℝ≥0∞) * limsup minus atTop := by gcongr
      _ = limsup (fun n => (d : ℝ≥0∞) * minus n) atTop :=
        (ENNReal.limsup_const_mul_of_ne_top hd).symm
      _ ≤ _ := limsup_le_limsup lower

end Q473Plus.Volume.Squeeze2520
#print axioms Q473Plus.Volume.Squeeze2520.projection_bounds
#print axioms Q473Plus.Volume.Squeeze2520.volume
