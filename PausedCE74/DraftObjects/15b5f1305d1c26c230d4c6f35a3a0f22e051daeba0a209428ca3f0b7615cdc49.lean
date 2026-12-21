import RestrictNat76

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S Y Z : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem restrict_comp76 (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) (v : Z ⟶ Y)
    (hvu : ⊤ ≤ (v ≫ u) ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) :
    u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu ≫ v.appTop =
      (v ≫ u).appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hvu := by
  simp [Scheme.Hom.appLE, Scheme.Hom.comp_app, Scheme.Hom.appTop,
    Category.assoc, Scheme.Hom.naturality, ← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
theorem restrict_comp_eval76 (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) (v : Z ⟶ Y)
    (p : MvPolynomial {r : Fin m // r ≠ j} Γ(S, ⊤)) :
    v.appTop.hom ((u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu).hom
      (ambientEval26 (S := S) j p)) =
      ((v ≫ u).appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤
        (fun z _ => hu (v z) trivial)).hom (ambientEval26 (S := S) j p) := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (restrict_comp76 j u hu v (fun z _ => hu (v z) trivial)))
    (ambientEval26 (S := S) j p)

end Cartier473
