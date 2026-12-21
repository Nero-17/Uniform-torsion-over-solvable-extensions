import AffineProduct94
import Cover09

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable (S : Scheme.{0}) [IsAffine S] {I : Type} (j : I)

theorem affine_chart99 : IsAffine (coordOpen j).toScheme :=
  coord_affine j

local notation "V" => (coordOpen j).toScheme

theorem affine_chart_product99 :
    IsPushout (terminal.from S).appTop (terminal.from (V)).appTop
      (prod.fst : S ⨯ (V) ⟶ S).appTop (prod.snd : S ⨯ (V) ⟶ (V)).appTop := by
  letI : IsAffine (V) := affine_chart99 j
  exact affine_product94 S (V)

end Cartier473
