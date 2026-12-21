import RestrictComp76

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

variable {S Y Z : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₁" => (prod.fst : P ⟶ S)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem actual_restriction86 (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) (v : Z ⟶ Y)
    (p : MvPolynomial {r : Fin m // r ≠ j} Γ(S, ⊤)) :
    ((v ≫ u).appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤
      (fun z _ => @hu (v z) trivial)).hom (ambientEval26 (S := S) j p) =
    v.appTop.hom (MvPolynomial.eval₂Hom (u ≫ π₁).appTop.hom
      (fun k : {r : Fin m // r ≠ j} =>
        ((u ≫ π₂).appLE (coordOpen j) ⊤ hu).hom (coordRatio k.val j)) p) := by
  exact (restrict_comp_eval76 j u hu v p).symm.trans
    (restrict_twice76 j u hu v p)

end Cartier473
