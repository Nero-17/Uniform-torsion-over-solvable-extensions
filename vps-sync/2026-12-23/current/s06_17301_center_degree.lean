import Mathlib

namespace Q473.CenterDegree17301
open Module

theorem center_degree (F D H : Type*) [Field F] [DivisionRing D] [AddCommGroup H]
    [Algebra ℚ F] [Algebra F D] [Module D H] [Module F H] [Module ℚ H]
    [IsScalarTower F D H] [IsScalarTower ℚ F H]
    [FiniteDimensional ℚ F] [FiniteDimensional F D]
    [FiniteDimensional D H] [FiniteDimensional F H]
    (s : ℕ) (hs : finrank F D = s ^ 2) (hm : finrank D H * s = 1) :
    Function.Surjective (algebraMap F D) ∧
    (∃ e : F ≃ₐ[F] D, ∀ x, e x = algebraMap F D x) ∧
    finrank ℚ F = finrank ℚ H := by
  have hm' : finrank D H = 1 := Nat.eq_one_of_dvd_one ⟨s, hm.symm⟩
  have hs' : s = 1 :=
    Nat.eq_one_of_dvd_one ⟨finrank D H, hm.symm.trans (Nat.mul_comm _ _)⟩
  have hd : finrank F D = 1 := by simp [hs, hs']
  obtain ⟨u, _, hu⟩ := finrank_eq_one_iff'.mp hd
  obtain ⟨a, ha⟩ := hu 1
  have ha' : a ≠ 0 := by
    intro h
    simp [h] at ha
  have surj : Function.Surjective (algebraMap F D) := by
    intro y
    obtain ⟨b, hb⟩ := hu y
    refine ⟨b / a, ?_⟩
    calc
      algebraMap F D (b / a) = (b / a) • (1 : D) := by rw [Algebra.smul_def, mul_one]
      _ = (b / a) • (a • u) := by rw [ha]
      _ = y := by rw [smul_smul, div_mul_cancel₀ _ ha', hb]
  let f : F →ₐ[F] D := Algebra.ofId F D
  have bij : Function.Bijective f := ⟨f.injective, surj⟩
  refine ⟨surj, ⟨AlgEquiv.ofBijective f bij, fun _ => rfl⟩, ?_⟩
  have hdim : finrank F H = 1 := by
    obtain ⟨w, hw, spanD⟩ := finrank_eq_one_iff'.mp hm'
    refine finrank_eq_one_iff'.mpr ⟨w, hw, ?_⟩
    intro x
    obtain ⟨d, hdw⟩ := spanD x
    obtain ⟨a, rfl⟩ := surj d
    exact ⟨a, by simpa only [IsScalarTower.algebraMap_smul] using hdw⟩
  rw [← Module.finrank_mul_finrank ℚ F H, hdim, mul_one]

end Q473.CenterDegree17301
