import Legendre473MixedOutputRestriction
namespace Q473.Legendre473.MixedOrigin
open CategoryTheory AlgebraicGeometry Q473Plus.Lie MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem mixedOutputAtPrime473 {R K : Type} [CommRing R] [Algebra ℚ R]
    [Field K] [Algebra ℚ K] [CharZero K]
    (g : Chart false →ₐ[ℚ] R) (f : Chart true →ₐ[ℚ] R)
    (t : R) (ht : (1-g (x false)*f (x true))*t = 1) :
    ∃ out : Chart false →ₐ[ℚ] R, ∀ (P : Ideal R) [P.IsPrime]
      (ψ : Localization.AtPrime P →ₐ[ℚ] K),
    let j := IsScalarTower.toAlgHom ℚ R (Localization.AtPrime P)
    let φ := ψ.comp j
    ∃ k : φ (f (y true))^2 = φ (f (x true))*(1-φ (f (x true)))*(1-3*φ (f (x true))),
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom j.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom out.toRingHom) ≫ legendreInl) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (φ.comp g))) +
          pointEquiv K (infinityPoint (φ (f (x true))) (φ (f (y true))) k)))).left := by
  obtain ⟨out, hout⟩ := mixedOutputRestriction473 (K := K) g f t ht
  refine ⟨out, ?_⟩
  intro P _ ψ
  exact hout (Localization.AtPrime P) (IsScalarTower.toAlgHom ℚ R (Localization.AtPrime P)) ψ

end Q473.Legendre473.MixedOrigin
