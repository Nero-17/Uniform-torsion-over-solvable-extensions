import Mathlib

namespace Q473Dual1205
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def liftDual (X : V ≃ₗ[K] V) :
    Module.Dual K V ≃ₗ[K] Module.Dual K V := X.symm.dualMap

theorem dual_ordered [FiniteDimensional K V] [Nontrivial V]
    (X Y : V ≃ₗ[K] V) (c : Kˣ)
    (h : ∀ v, X (Y v) = (c : K) • Y (X v)) :
    (∀ φ, liftDual X (liftDual Y φ) =
      (↑(c⁻¹) : K) • liftDual Y (liftDual X φ)) ∧
    ∀ d : Kˣ, (∀ φ, liftDual X (liftDual Y φ) =
      (d : K) • liftDual Y (liftDual X φ)) → d = c⁻¹ := by
  have hinv (v : V) :
      Y.symm (X.symm v) = (↑(c⁻¹) : K) • X.symm (Y.symm v) := by
    apply Y.injective
    apply X.injective
    rw [Y.apply_symm_apply, X.apply_symm_apply, map_smul, map_smul,
      h, X.apply_symm_apply, Y.apply_symm_apply, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hd (φ : Module.Dual K V) :
      liftDual X (liftDual Y φ) = (↑(c⁻¹) : K) • liftDual Y (liftDual X φ) := by
    apply LinearMap.ext
    intro v
    change φ (Y.symm (X.symm v)) = (↑(c⁻¹) : K) • φ (X.symm (Y.symm v))
    rw [hinv, map_smul]
  refine ⟨hd, ?_⟩
  intro d hd'
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply Units.ext
  apply smul_left_injective K hv
  apply (Module.evalEquiv K V).injective
  apply LinearMap.ext
  intro φ
  change φ ((d : K) • v) = φ ((↑(c⁻¹) : K) • v)
  rw [map_smul, map_smul]
  obtain ⟨ψ, rfl⟩ := (liftDual Y).surjective φ
  obtain ⟨χ, rfl⟩ := (liftDual X).surjective ψ
  exact DFunLike.congr_fun ((hd' χ).symm.trans (hd χ)) v

#print axioms dual_ordered
end Q473Dual1205
