import Restriction67

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

variable {S Y : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₁" => (prod.fst : P ⟶ S)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

private theorem eval_variable76 {R T σ : Type*} [CommRing R] [CommRing T]
    (c : R →+* T) (v : σ → T) (k : σ) :
    MvPolynomial.eval₂Hom c v (MvPolynomial.X k) = v k := by
  change MvPolynomial.eval₂ c v (MvPolynomial.X k) = v k
  rw [MvPolynomial.eval₂_X]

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
    simp only [RingHom.comp_apply, ambientEval26, eval_variable76]
    exact snd_restrict_coord67 j k.val u hu

end Cartier473

