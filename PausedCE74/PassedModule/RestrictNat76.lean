import RestrictEval74

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

variable {S Y Z : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₁" => (prod.fst : P ⟶ S)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem restrict_twice76 (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) (v : Z ⟶ Y)
    (p : MvPolynomial {r : Fin m // r ≠ j} Γ(S, ⊤)) :
    v.appTop.hom ((u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu).hom
      (ambientEval26 (S := S) j p)) =
    v.appTop.hom (MvPolynomial.eval₂Hom (u ≫ π₁).appTop.hom
      (fun k : {r : Fin m // r ≠ j} =>
        ((u ≫ π₂).appLE (coordOpen j) ⊤ hu).hom (coordRatio k.val j)) p) := by
  exact congrArg (fun b => v.appTop.hom b)
    (DFunLike.congr_fun (restrict_eval74 j u hu) p)

set_option backward.isDefEq.respectTransparency false in
theorem restrict_closed76 [IsAffine Y] (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) (v : Z ⟶ Y) [IsClosedImmersion v]
    (onto : Function.Surjective ((u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu).hom.comp
      (ambientEval26 (S := S) j))) :
    Function.Surjective (v.appTop.hom.comp
      (MvPolynomial.eval₂Hom (u ≫ π₁).appTop.hom
        (fun k : {r : Fin m // r ≠ j} =>
          ((u ≫ π₂).appLE (coordOpen j) ⊤ hu).hom (coordRatio k.val j)))) := by
  intro z
  have hv : Function.Surjective v.appTop.hom :=
    v.app_surjective ⊤ (isAffineOpen_top Y)
  obtain ⟨y, rfl⟩ := hv z
  obtain ⟨p, rfl⟩ := onto y
  exact ⟨p, (restrict_twice76 j u hu v p).symm⟩

end Cartier473
