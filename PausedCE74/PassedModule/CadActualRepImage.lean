import CadActualRep25

namespace Q473Plus.Cad

theorem actualRep_image_conjugacy2970
    {K L V W : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ) :
    ∃ χ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V),
      Function.Injective χ ∧
      ∃ u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L,
        Function.Injective u ∧
        ∀ b : V ≃ₗ[ZMod 3] V,
          ∃ ψ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V),
            ψ.range = χ.range.map (MulAut.conj b⁻¹).toMonoidHom ∧
            ∀ σ, ψ σ = b⁻¹ * χ σ * b ∧
              (b.trans e).trans (ρ σ) = (ψ σ).trans (b.trans e) ∧
              ∀ j, σ (u (b.trans e) j) = u (b.trans e) (ψ σ * j) := by
  obtain ⟨χ, hχ, u, hu, h⟩ := actualRep_all_changes2970 e ρ faithful
  refine ⟨χ, hχ, u, hu, ?_⟩
  intro b
  refine ⟨(MulAut.conj b⁻¹).toMonoidHom.comp χ, ?_, ?_⟩
  · apply SetLike.ext
    intro x
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨χ σ, ⟨σ, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, rfl⟩
  · intro σ
    have heq : ((MulAut.conj b⁻¹).toMonoidHom.comp χ) σ = b⁻¹ * χ σ * b := by
      change b⁻¹ * χ σ * (b⁻¹)⁻¹ = _
      rw [inv_inv]
    rw [heq]
    exact ⟨rfl, h b σ⟩

end Q473Plus.Cad
