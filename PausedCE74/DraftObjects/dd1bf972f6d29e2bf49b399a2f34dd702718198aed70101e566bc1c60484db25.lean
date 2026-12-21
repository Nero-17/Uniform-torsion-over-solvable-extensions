import Restriction67

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

variable {S Y : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₁" => (prod.fst : P ⟶ S)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem restrict_eval74 (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) :
    (u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu).hom.comp (ambientEval26 (S := S) j) =
      MvPolynomial.eval₂Hom (u ≫ π₁).appTop.hom
        (fun k : {r : Fin m // r ≠ j} =>
          ((u ≫ π₂).appLE (coordOpen j) ⊤ hu).hom (coordRatio k.val j)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, ambientEval26, MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (fst_restrict67 j u hu)) a
  · intro k
    simp only [RingHom.comp_apply, ambientEval26, MvPolynomial.eval₂Hom_X]
    exact snd_restrict_coord67 j k.val u hu

end Cartier473
