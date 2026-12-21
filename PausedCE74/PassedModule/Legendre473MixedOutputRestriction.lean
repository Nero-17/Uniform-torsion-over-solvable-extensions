import Legendre473MixedActualOutput
namespace Q473.Legendre473.MixedOrigin
open CategoryTheory AlgebraicGeometry Q473Plus.Lie MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem mixedOutputRestriction473 {R K : Type} [CommRing R] [Algebra ℚ R]
    [Field K] [Algebra ℚ K] [CharZero K]
    (g : Chart false →ₐ[ℚ] R) (f : Chart true →ₐ[ℚ] R)
    (t : R) (ht : (1-g (x false)*f (x true))*t = 1) :
    ∃ out : Chart false →ₐ[ℚ] R, ∀ (T : Type) [CommRing T] [Algebra ℚ T]
      (j : R →ₐ[ℚ] T) (ψ : T →ₐ[ℚ] K),
    let φ := ψ.comp j
    ∃ k : φ (f (y true))^2 = φ (f (x true))*(1-φ (f (x true)))*(1-3*φ (f (x true))),
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom j.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom out.toRingHom) ≫ legendreInl) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (φ.comp g))) +
          pointEquiv K (infinityPoint (φ (f (x true))) (φ (f (y true))) k)))).left := by
  obtain ⟨out, hout⟩ := mixedActualOutput473 (K := K) g f t ht
  refine ⟨out, ?_⟩
  intro T _ _ j ψ
  obtain ⟨k, hk⟩ := hout (ψ.comp j)
  refine ⟨k, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  exact hk

end Q473.Legendre473.MixedOrigin
