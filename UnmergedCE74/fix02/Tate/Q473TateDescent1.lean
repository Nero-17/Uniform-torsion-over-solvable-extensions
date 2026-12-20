import Q473TateFiber1

namespace Q473Plus.Cad

variable {d : ℕ} {T Γ : Type*} [AddCommGroup T] [Module (ZMod 3) T] [Group Γ]

/-- The matrix representation in the chosen marking, viewed as automorphisms
of the constant coordinate module. -/
def levelThreeMarkedRepresentation
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (m : (Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] T) :
    Γ →* ((Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3)) where
  toFun σ := (m.trans (ρ σ)).trans m.symm
  map_one' := by
    rw [map_one]
    apply LinearEquiv.ext
    intro x
    exact m.symm_apply_apply x
  map_mul' σ τ := by
    rw [map_mul]
    apply LinearEquiv.ext
    intro x
    change m.symm (ρ σ (ρ τ (m x))) =
      m.symm (ρ σ (m (m.symm (ρ τ (m x)))))
    rw [m.apply_symm_apply]

/-- Both coordinate descriptions select the same anti-homomorphism.
Its pointwise inverse is the marked representation. -/
theorem levelThreeFiberInverseDescent
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (m : (Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] T)
    (c : T ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3)) :
    ∃! a : Γ → ((Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3)),
      (∀ σ, (a σ).symm.trans m = m.trans (ρ σ) ∧
        (a σ).symm.trans (levelThreeFiberCoordinates c m) =
          levelThreeFiberCoordinates c (m.trans (ρ σ))) ∧
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ, (a σ)⁻¹ = levelThreeMarkedRepresentation ρ m σ) := by
  let R := levelThreeMarkedRepresentation ρ m
  have mark (σ : Γ) : ((R σ)⁻¹).symm.trans m = m.trans (ρ σ) := by
    apply LinearEquiv.ext
    intro x
    exact m.apply_symm_apply (ρ σ (m x))
  refine ⟨fun σ => (R σ)⁻¹, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ
    refine ⟨mark σ, ?_⟩
    rw [← mark σ]
    apply LinearEquiv.ext
    intro x
    rfl
  · change (R 1)⁻¹ = 1
    rw [map_one, inv_one]
  · intro σ τ
    change (R (σ * τ))⁻¹ = (R τ)⁻¹ * (R σ)⁻¹
    rw [map_mul, mul_inv_rev]
  · intro σ
    exact inv_inv (R σ)
  · intro a ha
    funext σ
    obtain ⟨g, _, unique⟩ := levelThreeUniqueChange m (m.trans (ρ σ))
    exact (unique _ (ha.1 σ).1).trans (unique _ (mark σ)).symm

end Q473Plus.Cad

