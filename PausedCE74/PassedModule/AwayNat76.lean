import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

variable {S Y : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem away_variable_app76 (j : Fin m) (k : {r : Fin m // r ≠ j}) (u : Y ⟶ P) :
    (u.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (MvPolynomial.X k)) =
      ((u ≫ π₂).app (coordOpen j)).hom (coordRatio k.val j) := by
  have hx : ambientEval26 (S := S) j (MvPolynomial.X k) = linear07_coord S j k.val := by
    simp [ambientEval26]
  exact congrArg (fun z => (u.app (π₂ ⁻¹ᵁ coordOpen j)).hom z) hx

set_option backward.isDefEq.respectTransparency false in
theorem away_variable_restrict76 (j : Fin m) (k : {r : Fin m // r ≠ j}) (u : Y ⟶ P)
    (V : Y.Opens) (hV : V ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) :
    (u.appLE (π₂ ⁻¹ᵁ coordOpen j) V hV).hom
      (ambientEval26 (S := S) j (MvPolynomial.X k)) =
      ((u ≫ π₂).appLE (coordOpen j) V hV).hom (coordRatio k.val j) := by
  exact congrArg (fun z => (Y.presheaf.map (homOfLE hV).op).hom z)
    (away_variable_app76 j k u)

end Cartier473
