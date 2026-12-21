import Cover24
import Q473Plus.Effect.CoordinateAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {I : Type}
    (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i] (j : I)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem coord_pivot25 : coordRatio j j = 1 := by
  have hp : awayRatio j j = 1 := by
    apply HomogeneousLocalization.val_injective
    unfold awayRatio
    erw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
      Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, one_mul]
  change Proj.awayToSection (grading I) (MvPolynomial.X j) (awayRatio j j) = 1
  rw [hp, map_one]

set_option backward.isDefEq.respectTransparency false in
theorem chart_pivot25 : chart_eval24 i j (MvPolynomial.X j) = 1 := by
  rw [chart_eval24_X]
  unfold linear07_coord
  rw [coord_pivot25, map_one, map_one]

theorem chart_pivot_ker25 :
    MvPolynomial.X j - 1 ∈ RingHom.ker (chart_eval24 i j) := by
  rw [RingHom.mem_ker, map_sub, chart_pivot25, map_one, sub_self]
end Cartier473
