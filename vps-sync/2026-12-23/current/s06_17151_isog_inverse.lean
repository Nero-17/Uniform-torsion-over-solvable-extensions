import Mathlib

namespace Q473.S06_17151

theorem isog_inverse {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (u : A →ₗ[ℚ] B) (v : B →ₗ[ℚ] A)
    (n : ℕ) (hn : 0 < n)
    (hA : ∀ x, v (u x) = (n : ℚ) • x)
    (hB : ∀ y, u (v y) = (n : ℚ) • y) :
    ∃ e : A ≃ₗ[ℚ] B, e.toLinearMap = u ∧
      e.symm.toLinearMap = (n : ℚ)⁻¹ • v ∧
      ∀ T : Module.End ℚ A, e.conjAlgEquiv ℚ T =
        (n : ℚ)⁻¹ • (u.comp (T.comp v)) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  let e : A ≃ₗ[ℚ] B :=
    { toLinearMap := u
      invFun := fun y => (n : ℚ)⁻¹ • v y
      left_inv := by
        intro x
        change (n : ℚ)⁻¹ • v (u x) = x
        rw [hA, inv_smul_smul₀ hn']
      right_inv := by
        intro y
        change u ((n : ℚ)⁻¹ • v y) = y
        rw [map_smul, hB, inv_smul_smul₀ hn'] }
  refine ⟨e, rfl, ?_, ?_⟩
  · ext y
    rfl
  · intro T
    ext y
    change u (T ((n : ℚ)⁻¹ • v y)) = (n : ℚ)⁻¹ • u (T (v y))
    rw [map_smul, map_smul]

end Q473.S06_17151
