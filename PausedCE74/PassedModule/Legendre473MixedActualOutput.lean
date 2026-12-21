import Legendre473MixedOutputSpec
import Legendre473MixedEquation
import Legendre473RefinedCubicEval
namespace Q473.Legendre473.MixedOrigin
open CategoryTheory AlgebraicGeometry Q473Plus.Lie MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem mixedActualOutput473 {R K : Type} [CommRing R] [Algebra ℚ R]
    [Field K] [Algebra ℚ K] [CharZero K]
    (g : Chart false →ₐ[ℚ] R) (f : Chart true →ₐ[ℚ] R)
    (t : R) (ht : (1-g (x false)*f (x true))*t = 1) :
    ∃ out : Chart false →ₐ[ℚ] R, ∀ (φ : R →ₐ[ℚ] K),
    ∃ k : φ (f (y true))^2 = φ (f (x true))*(1-φ (f (x true)))*(1-3*φ (f (x true))),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom out.toRingHom) ≫ legendreInl) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (φ.comp g))) +
          pointEquiv K (infinityPoint (φ (f (x true))) (φ (f (y true))) k)))).left := by
  have hi : f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true)) := by
    have he := congrArg f (chart_equation true)
    unfold x y
    simp [equation, map_ofNat] at he
    exact sub_eq_zero.mp he
  have hm := mixed_equation _ _ _ _ t (finite_relation g) hi ht
  have H : aeval ![mixedX (g (x false)) (g (y false)) (f (x true)) (f (y true)) t,
      mixedY (g (x false)) (g (y false)) (f (x true)) (f (y true)) t]
      (equation false) = 0 := by
    simpa [equation] using sub_eq_zero.mpr hm
  refine ⟨chartEval false _ _ H, fun φ => ?_⟩
  exact mixedOutputSpec g f _ φ t ht (chartEval_x _ _ _ _) (chartEval_y _ _ _ _)

end Q473.Legendre473.MixedOrigin
