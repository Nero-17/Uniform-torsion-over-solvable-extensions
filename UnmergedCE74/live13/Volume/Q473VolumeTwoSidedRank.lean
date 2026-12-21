import Mathlib
open Module Filter
namespace Q473Plus.Cad
theorem volume_two_sided_rank {d h a s lo hi : ℕ}
    (lower : d * lo ≤ a) (upper : a ≤ d * hi)
    (minus : h ≤ lo + s) (plus : hi ≤ h + s) :
    |(a : ℝ) - (d : ℝ) * h| ≤ (d : ℝ) * s := by
  have hl : d * h ≤ a + d * s := by
    calc
      d * h ≤ d * (lo + s) := Nat.mul_le_mul_left d minus
      _ = d * lo + d * s := Nat.mul_add _ _ _
      _ ≤ a + d * s := add_le_add lower le_rfl
  have hu : a ≤ d * h + d * s := by
    calc
      a ≤ d * hi := upper
      _ ≤ d * (h + s) := Nat.mul_le_mul_left d plus
      _ = d * h + d * s := Nat.mul_add _ _ _
  have hl' : (d : ℝ) * h ≤ a + (d : ℝ) * s := by exact_mod_cast hl
  have hu' : (a : ℝ) ≤ (d : ℝ) * h + (d : ℝ) * s := by exact_mod_cast hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem volume_two_sided_sections {D H A S L U : Type} [Fintype D]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (lo : (D → L) →ₗ[ℂ] A) (hi : A →ₗ[ℂ] (D → U))
    (injlo : Function.Injective lo) (injhi : Function.Injective hi)
    (minus : H →ₗ[ℂ] S) (plus : U →ₗ[ℂ] S)
    (km : LinearMap.ker minus ≃ₗ[ℂ] L) (kp : LinearMap.ker plus ≃ₗ[ℂ] H) :
    |(finrank ℂ A : ℝ) - (Fintype.card D : ℝ) * finrank ℂ H| ≤
      (Fintype.card D : ℝ) * finrank ℂ S := by
  refine volume_two_sided_rank (lo := finrank ℂ L) (hi := finrank ℂ U) ?_ ?_ ?_ ?_
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective injlo
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective injhi
  · have h := minus.finrank_range_add_finrank_ker
    rw [km.finrank_eq] at h
    have hr := (LinearMap.range minus).finrank_le
    omega
  · have h := plus.finrank_range_add_finrank_ker
    rw [kp.finrank_eq] at h
    have hr := (LinearMap.range plus).finrank_le
    omega
end Q473Plus.Cad
