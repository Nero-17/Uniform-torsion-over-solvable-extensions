import Q473Plus.Effect.ProjectiveFin
import Q473Plus.Effect.ProjectiveProper
import AtlasComplexGI
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem finiteProjectiveTarget {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ))
    (h : ∃ (I : Type) (_ : Finite I) (g : X ⟶ projective I),
       IsClosedImmersion (prod.lift π g)) :
    IsSeparated π ∧ GeometricallyIrreducible π ∧
    ∃ (b : ℕ) (g : X ⟶ projective (Fin b)), IsClosedImmersion (prod.lift π g) := by
  classical
  obtain ⟨I,fin,g,closed⟩ := h
  letI := Fintype.ofFinite I
  haveI := projective_proper π g
  obtain ⟨r,f,hf⟩ := projective_fin π g
  exact ⟨inferInstance, Atlas.Query.complexIntegralGI π, r+1,f,hf⟩
#print axioms finiteProjectiveTarget
end Q473Plus.Effect.Payload
