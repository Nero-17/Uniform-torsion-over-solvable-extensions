import Q473TateDescent1
import Q473TateDescent2

namespace Q473Plus.Cad.LevelThree
open TateFrame

variable {Λ T Γ : Type*} [AddCommGroup Λ] [AddCommGroup T]
  [Module (ZMod 3) T] [Group Γ] {g : ℕ}

def quotientTripleAction (u : Λ ≃+ Λ) :
    Quotient (tripleRelation Λ) → Quotient (tripleRelation Λ) :=
  Quotient.map u (by
    intro x y h
    obtain ⟨z, hz⟩ := h
    exact ⟨u z, by rw [← map_sub, hz, map_nsmul]⟩)

/-- The inverse marking cocycle acts in the coordinates obtained by
reducing lattice representatives and then applying the inverse marking. -/
theorem actualThreeFiberRepresentation
    (r : Λ →+ T) (ker : ∀ x, r x = 0 ↔ ∃ y : Λ, x = (3 : ℕ) • y)
    (surj : Function.Surjective r) (m : Marking g T)
    (u : Γ →* (Λ ≃ₗ[ℤ] Λ)) (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (equiv : ∀ σ x, r (u σ x) = ρ σ (r x)) :
    ∃ a : Γ → (Standard g ≃ₗ[ZMod 3] Standard g),
      (∀ σ, (a σ).symm.trans m = m.trans (ρ σ)) ∧
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ, (a σ)⁻¹ = levelThreeMarkedRepresentation ρ m σ) ∧
      (∀ σ q, markedFiberEquiv r ker surj m (quotientTripleAction (u σ).toAddEquiv q) =
        ((a σ)⁻¹) (markedFiberEquiv r ker surj m q)) := by
  obtain ⟨a, ⟨ha, h1, hmul, hinv⟩, _⟩ := levelThreeFiberInverseDescent ρ m m.symm
  refine ⟨a, fun σ => (ha σ).1, h1, hmul, hinv, ?_⟩
  intro σ q
  rw [hinv]
  refine Quotient.inductionOn q ?_
  intro x
  change m.symm (r (u σ x)) = m.symm (ρ σ (m (m.symm (r x))))
  rw [equiv, m.apply_symm_apply]

end Q473Plus.Cad.LevelThree



