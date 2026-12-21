import Q473VolumeFreeFibreRank

namespace Q473Plus.Cad

open Module

noncomputable def volume_center_evaluation
    (A : Type) [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [Fintype (A →ₐ[ℂ] ℂ)]
    (separate : ∀ x : A, (∀ p : A →ₐ[ℂ] ℂ, p x = 0) → x = 0) :
    A ≃ₐ[ℂ] ((A →ₐ[ℂ] ℂ) → ℂ) := by
  classical
  let ev : A →ₐ[ℂ] ((A →ₐ[ℂ] ℂ) → ℂ) := Pi.algHom ℂ _ (fun p => p)
  have inj : Function.Injective ev.toLinearMap := by
    intro x y h
    apply sub_eq_zero.mp
    apply separate
    intro p
    rw [map_sub, sub_eq_zero]
    exact congrFun h p
  have eq : finrank ℂ A = finrank ℂ ((A →ₐ[ℂ] ℂ) → ℂ) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ (A →ₐ[ℂ] ℂ))]
    simpa only [Nat.card_eq_fintype_card] using card_algHom_le_finrank ℂ A ℂ
  exact AlgEquiv.ofBijective ev ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩

theorem volume_tensor_center_count
    {R K M U I : Type} [CommRing R] [Field K] [Algebra R K] [Algebra R ℂ]
    [CommRing M] [Algebra R M] [AddCommGroup U] [Module K U] [Fintype I]
    [Fintype (TensorProduct R ℂ M →ₐ[ℂ] ℂ)]
    (basis : Module.Basis I R M)
    (generic : TensorProduct R K M ≃ₗ[K] U)
    (separate : ∀ x : TensorProduct R ℂ M,
      (∀ p : TensorProduct R ℂ M →ₐ[ℂ] ℂ, p x = 0) → x = 0) :
    Fintype.card (TensorProduct R ℂ M →ₐ[ℂ] ℂ) = finrank K U := by
  letI : FiniteDimensional ℂ (TensorProduct R ℂ M) :=
    Module.Finite.of_basis (Module.Basis.baseChange ℂ basis)
  exact volume_free_fibre_center_count basis generic (LinearEquiv.refl ℂ _)
    (volume_center_evaluation _ separate)

#print axioms volume_tensor_center_count
end Q473Plus.Cad

