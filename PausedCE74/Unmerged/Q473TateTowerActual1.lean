import Q473TateActual1
import Q473TateTowerReduction

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7

theorem towerThreeFiberRepresentation (R : Type*) [CommRing R]
    {M Γ : Type*} [AddCommGroup M] [Module R M] [Group Γ] {g : ℕ}
    [Module (ZMod 3) (threePoints M)]
    (div3 : Function.Surjective (fun x : M => (3 : ℕ) • x))
    (m : Marking g (threePoints M))
    (u : Γ →* (tower R 3 M ≃ₗ[ℤ] tower R 3 M))
    (ρ : Γ →* ((threePoints M) ≃ₗ[ZMod 3] (threePoints M)))
    (first : ∀ σ x, (u σ x).val 1 = (ρ σ (reduceTowerThree R M x)).val) :
    ∃ a : Γ → (Standard g ≃ₗ[ZMod 3] Standard g),
      (∀ σ, (a σ).symm.trans m = m.trans (ρ σ)) ∧
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ, (a σ)⁻¹ = levelThreeMarkedRepresentation ρ m σ) ∧
      (∀ σ q, markedFiberEquiv (reduceTowerThree R M) (reduceTowerThree_kernel R M)
        (reduceTowerThree_onto R M div3) m (quotientTripleAction (u σ).toAddEquiv q) =
        ((a σ)⁻¹) (markedFiberEquiv (reduceTowerThree R M) (reduceTowerThree_kernel R M)
          (reduceTowerThree_onto R M div3) m q)) := by
  exact actualThreeFiberRepresentation (reduceTowerThree R M)
    (reduceTowerThree_kernel R M) (reduceTowerThree_onto R M div3) m u ρ
    (fun σ x => Subtype.ext (first σ x))

end Q473Plus.Cad.LevelThree

