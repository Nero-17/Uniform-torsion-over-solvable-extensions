import Q473Plus.Volume.AtlasCost
import Q473Plus.Effect.RatioDimension
open CategoryTheory AlgebraicGeometry Module Q473Plus.Volume.Cartier
namespace Q473Plus.Effect.Payload
theorem volume_generic_image {ι : Type} {j : ℕ} (Y : Resolution ι j)
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules)
    (e : stalkSpace (linePower D j) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
    (sectionOf : Y.regular → Γ(linePower D j, ⊤)) :
    letI := baseField π
    ∀ f : Y.regular →ₗ[ℂ] X.functionField,
      (∀ s, f s = e (genericValue (linePower D j) (sectionOf s))) →
      (↑(LinearMap.range f) : Set X.functionField) ⊆ Set.range (e ∘ genericValue (linePower D j)) ∧
      finrank ℂ (LinearMap.range f) + finrank ℂ (LinearMap.ker f) = finrank ℂ Y.regular := by
  letI := baseField π
  intro f hf
  refine ⟨?_, f.finrank_range_add_finrank_ker⟩
  rintro _ ⟨s, rfl⟩
  exact ⟨sectionOf s, (hf s).symm⟩
end Q473Plus.Effect.Payload
