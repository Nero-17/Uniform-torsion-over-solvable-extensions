import Mathlib
namespace Cartier473
variable {R : Type*} [CommRing R] {J : Ideal R}
theorem frameApply164 (e : R ≃ₗ[R] J) (x : R) :
    (e x : R) = x * (e 1 : R) := by
  have h : e x = x • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  exact congrArg Subtype.val h

theorem frameMul164 (e f : R ≃ₗ[R] J) :
    e.symm (f 1) * f.symm (e 1) = 1 := by
  apply f.injective
  rw [← smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply]
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]

theorem frameChange164 (e f : R ≃ₗ[R] J) :
    ∃! u : Rˣ, (f 1 : R) = (u : R) * (e 1 : R) := by
  let u : Rˣ := ⟨e.symm (f 1), f.symm (e 1), frameMul164 e f, frameMul164 f e⟩
  have hu : (f 1 : R) = (u : R) * (e 1 : R) := by
    change (f 1 : R) = e.symm (f 1) * (e 1 : R)
    rw [← frameApply164, LinearEquiv.apply_symm_apply]
  refine ⟨u,hu,?_⟩
  intro v hv
  apply Units.ext
  apply e.injective
  apply Subtype.ext
  exact (frameApply164 e (v : R)).trans (hv.symm.trans (hu.trans (frameApply164 e (u : R)).symm))

theorem ratioChange164 (a u v : Rˣ) (n : ℕ) :
    (a ^ n * u)⁻¹ * (a ^ n * v) = u⁻¹ * v := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
end Cartier473
