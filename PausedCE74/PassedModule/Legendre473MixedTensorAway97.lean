import Legendre473MixedActualOutput
import Legendre473RefinedTwoLifts
namespace Q473.Legendre473.MixedOrigin
open CategoryTheory AlgebraicGeometry Q473Plus.Lie MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct
noncomputable section

theorem mixedAway97 {A K : Type} [CommRing A] [Algebra ℚ A]
    [Field K] [Algebra ℚ K] [CharZero K]
    (a : Chart false →ₐ[ℚ] A) (b : Chart true →ₐ[ℚ] A) :
    let d := 1-a (x false)*b (x true)
    let g := (refinedFirstGeneric473 d).comp a
    let f := (refinedFirstGeneric473 d).comp b
    ∃ out : Chart false →ₐ[ℚ] Localization.Away d, ∀ (φ : Localization.Away d →ₐ[ℚ] K),
    ∃ k : φ (f (y true))^2 = φ (f (x true))*(1-φ (f (x true)))*(1-3*φ (f (x true))),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom out.toRingHom) ≫ legendreInl) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (φ.comp g))) +
          pointEquiv K (infinityPoint (φ (f (x true))) (φ (f (y true))) k)))).left := by
  intro d g f
  apply mixedActualOutput473 (K := K) g f (IsLocalization.Away.invSelf
    (S := Localization.Away d) d)
  have h : refinedFirstGeneric473 d d = 1-g (x false)*f (x true) := by
    change refinedFirstGeneric473 d (1-a (x false)*b (x true)) = _
    rw [map_sub, map_one, map_mul]
    rfl
  rw [← h]
  exact IsLocalization.Away.mul_invSelf (S := Localization.Away d) d

def mixedTensorAway97 (K : Type) [Field K] [Algebra ℚ K] [CharZero K] :=
  mixedAway97 (K := K) (A := Chart false ⊗[ℚ] Chart true)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

end
end Q473.Legendre473.MixedOrigin
