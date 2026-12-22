import Q473Plus.Effect.BaseChangeRank
import Q473Plus.Effect.RelativeSmooth
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {X B : Scheme.{0}} [IsIntegral X] [IsIntegral B]
    (π : X ⟶ B) [IsDominant π]
theorem openSmoothImage (U : X.Opens) (hd : Dense (U : Set X))
    (hs : Smooth (U.ι ≫ π)) :
    IsOpen (π '' (U : Set X)) ∧ Dense (π '' (U : Set X)) ∧
    ∀ b ∈ π '' (U : Set X), ∃ x ∈ U, π x = b := by
  have e : π '' (U : Set X) = Set.range (U.ι ≫ π) := by
    ext b
    exact ⟨fun ⟨x,h,hb⟩ => ⟨⟨x,h⟩,hb⟩, fun ⟨x,hb⟩ => ⟨x.val,x.property,hb⟩⟩
  refine ⟨?_, ?_, fun _ h => h⟩
  · rw [e]
    exact (U.ι ≫ π).isOpenMap.isOpen_range
  · exact IsOpen.dense (by rw [e]; exact (U.ι ≫ π).isOpenMap.isOpen_range) (hd.nonempty.image π)

theorem smoothBaseDrop [LocallyOfFinitePresentation π]
    {K : Type} [Field K] [CharZero K] (t : B ⟶ Spec (CommRingCat.of K))
    {d : ℕ} (dim : topologicalKrullDim B ≤ d) :
    IsOpen (π '' (π.smoothLocus : Set X)) ∧ Dense (π '' (π.smoothLocus : Set X)) ∧
    (∀ b ∈ π '' (π.smoothLocus : Set X), ∃ x ∈ π.smoothLocus, π x = b) ∧
    topologicalKrullDim ↥((π '' (π.smoothLocus : Set X))ᶜ : Set B) < d := by
  obtain ⟨hd,hs⟩ := denseSmoothRestriction π t
  obtain ⟨op,de,hit⟩ := openSmoothImage π π.smoothLocus hd hs
  exact ⟨op,de,hit,complement_dim_lt dim op de.nonempty⟩
#print axioms smoothBaseDrop
end Q473Plus.Effect.Payload.GeometricFamily
