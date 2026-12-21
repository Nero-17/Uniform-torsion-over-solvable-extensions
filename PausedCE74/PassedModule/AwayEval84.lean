import AwayDual77

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S Y : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem away_eval_inverse84 (u : Y ⟶ P) (j k : Fin m) (hne : j ≠ k)
    (V : Y.Opens) (hj : V ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j))
    (hk : V ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen k)) :
    (u.appLE (π₂ ⁻¹ᵁ coordOpen k) V hk).hom
      (ambientEval26 (S := S) k (MvPolynomial.X ⟨j, hne⟩)) *
    (u.appLE (π₂ ⁻¹ᵁ coordOpen j) V hj).hom
      (ambientEval26 (S := S) j (MvPolynomial.X ⟨k, Ne.symm hne⟩)) = 1 := by
  rw [away_variable_restrict76 k ⟨j, hne⟩ u V hk,
    away_variable_restrict76 j ⟨k, Ne.symm hne⟩ u V hj]
  exact away_dual77 (u ≫ π₂) j k V hj hk

end Cartier473
