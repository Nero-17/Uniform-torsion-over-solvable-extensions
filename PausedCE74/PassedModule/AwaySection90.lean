import JoinStandard26
import Q473Plus.Effect.CoordinateAlgebra

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem away_section_surjective90 {I : Type} (j : I) :
    Function.Surjective (Proj.awayToSection (grading I) (MvPolynomial.X j)) := by
  let e := Proj.basicOpenIsoAway (grading I) (MvPolynomial.X j)
    (MvPolynomial.isHomogeneous_X ℤ j) (by decide)
  intro x
  exact ⟨e.inv.hom x, ConcreteCategory.congr_hom e.inv_hom_id x⟩

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem away_product_variable90 (j : Fin m) (k : {r : Fin m // r ≠ j}) :
    ambientEval26 (S := S) j (MvPolynomial.X k) =
      ((π₂).app (coordOpen j)).hom
        (Proj.awayToSection (grading (Fin m)) (MvPolynomial.X j) (awayRatio k.val j)) := by
  change ambientEval26 (S := S) j (MvPolynomial.X k) = linear07_coord S j k.val
  simp [ambientEval26]

end Cartier473
