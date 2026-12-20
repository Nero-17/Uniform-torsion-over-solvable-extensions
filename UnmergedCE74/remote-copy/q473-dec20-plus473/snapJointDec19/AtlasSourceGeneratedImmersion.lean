import AtlasSourceChartClosed
import AtlasSourceCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
theorem sourceGeneratedImmersion {U B : Scheme.{0}} [IsAffine U] [IsAffine B]
    (d : U ⟶ B) {I : Type} (x : I → Γ(U,⊤))
    (full : letI := d.appTop.hom.toAlgebra
            Algebra.adjoin Γ(B,⊤) (Set.range x) = ⊤) :
    ∃ g : U ⟶ projective (Option I), IsImmersion (prod.lift d g) := by
  obtain ⟨g,hg⟩ := sourceCoordinates x
  let j := (coord_affine (none : Option I)).fromSpec
  exact ⟨g ≫ j,sourceChartGenerated d g j x hg full⟩
#print axioms sourceGeneratedImmersion
end Q473Plus.Effect.Payload
