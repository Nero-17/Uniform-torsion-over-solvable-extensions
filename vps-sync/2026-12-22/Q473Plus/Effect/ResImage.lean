import Q473Plus.Effect.OpenIntegral
import Q473Plus.Effect.SmoothImage
namespace Q473Open
open CategoryTheory AlgebraicGeometry
theorem resImageIntegral {X B : Scheme.{0}} (π : X ⟶ B) [GeometricallyIntegral π]
    (U : X.Opens) (V : B.Opens) (e : U ≤ π ⁻¹ᵁ V) (h : (V : Set B) = π '' (U : Set X)) :
    Surjective (π.resLE V U e) ∧ GeometricallyIntegral (π.resLE V U e) := by
  have hs : Surjective (π.resLE V U e) := by
    constructor
    intro b
    obtain ⟨x,hx,hb⟩ := (show b.val ∈ π '' (U : Set X) from h ▸ b.property)
    refine ⟨⟨x,hx⟩, Subtype.ext ?_⟩
    rw [Scheme.Hom.coe_resLE_apply]
    exact hb
  exact ⟨hs, open_square U.ι π _ V.ι (Scheme.Hom.resLE_comp_ι π e).symm⟩
end Q473Open
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
theorem smoothImageIntegral {X B : Scheme.{0}} [IsIntegral X] [IsIntegral B]
    (π : X ⟶ B) [IsDominant π] [LocallyOfFinitePresentation π] [GeometricallyIntegral π]
    {K : Type} [Field K] [CharZero K] (t : B ⟶ Spec (CommRingCat.of K)) :
    ∃ V : B.Opens, ∃ e : π.smoothLocus ≤ π ⁻¹ᵁ V,
      (V : Set B) = π '' (π.smoothLocus : Set X) ∧ Dense (V : Set B) ∧
      Surjective (π.resLE V π.smoothLocus e) ∧ GeometricallyIntegral (π.resLE V π.smoothLocus e) := by
  obtain ⟨hd,hs⟩ := denseSmoothRestriction π t
  obtain ⟨op,de,_⟩ := openSmoothImage π π.smoothLocus hd hs
  let V : B.Opens := ⟨_,op⟩
  have e : π.smoothLocus ≤ π ⁻¹ᵁ V := fun x hx => ⟨x,hx,rfl⟩
  exact ⟨V,e,rfl,de,Q473Open.resImageIntegral π _ V e rfl⟩
#print axioms smoothImageIntegral
end Q473Plus.Effect.Payload.GeometricFamily
