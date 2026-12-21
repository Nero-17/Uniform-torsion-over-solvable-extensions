import AffineProduct94
import Cover09

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable (S : Scheme.{0}) [IsAffine S] {I : Type} (j : I)

theorem affine_chart99 : IsAffine (coordOpen j).toScheme :=
  coord_affine j



theorem affine_chart_product99 :
    IsPushout (terminal.from S).appTop (terminal.from ((coordOpen j).toScheme)).appTop
      (prod.fst : S ⨯ ((coordOpen j).toScheme) ⟶ S).appTop (prod.snd : S ⨯ ((coordOpen j).toScheme) ⟶ ((coordOpen j).toScheme)).appTop := by
  letI : IsAffine ((coordOpen j).toScheme) := affine_chart99 j
  exact affine_product94 S ((coordOpen j).toScheme)

end Cartier473
