import Legendre473ProperJoin
import Legendre473ProperBase
import Legendre473ProperOpens
import Legendre473ProperInter
import Legendre473ProperCompat

open AlgebraicGeometry CategoryTheory MvPolynomial Q473Plus.Effect.RankTables
namespace Q473.Legendre473
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "G" => homogeneousSubmodule (Fin 2) ℚ

theorem legendreLineIn_cover (z : Proj G) : ∃ b, z ∈ Set.range (legendreLineIn b) := by
  have h : (legendreLineIn true).opensRange ⊔ (legendreLineIn false).opensRange = ⊤ := by
    change (Spec.map legendre473_chart_zero_equiv.toCommRingCatIso.hom ≫
      Proj.awayι G (X (0 : Fin 2)) (show X _ ∈ G 1 from isHomogeneous_X _ _) (by decide)).opensRange ⊔
      (Spec.map legendre473_chart_equiv.toCommRingCatIso.hom ≫
      Proj.awayι G (X (1 : Fin 2)) (show X _ ∈ G 1 from isHomogeneous_X _ _) (by decide)).opensRange = ⊤
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
      Proj.opensRange_awayι, Proj.opensRange_awayι, legendre473_projective_line_cover]
  have hz : z ∈ (legendreLineIn true).opensRange ⊔ (legendreLineIn false).opensRange := by
    rw [h]
    trivial
  rcases hz with hz | hz
  · exact ⟨true, hz⟩
  · exact ⟨false, hz⟩

theorem legendreToBase_proper : IsProper legendreToBase := by
  refine legendre_proper_of_line legendre473_line_base legendreLineIn legendreLineIn_cover
    ?_ legendre_coords_compat legendreLineIn_inter
  intro b
  cases b
  · exact legendre473_affine_chart_base (X (1 : Fin 2)) (isHomogeneous_X _ _) legendre473_chart_equiv
  · exact legendre473_affine_chart_base (X (0 : Fin 2)) (isHomogeneous_X _ _) legendre473_chart_zero_equiv

end
end Q473.Legendre473
