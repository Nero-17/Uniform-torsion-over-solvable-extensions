import Legendre473MixedLocalPointAdd

namespace Q473.Legendre473.MixedOrigin
open CategoryTheory AlgebraicGeometry Q473Plus.Lie MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem mixedOutputSpec {R K : Type} [CommRing R] [Algebra ℚ R]
    [Field K] [Algebra ℚ K] [CharZero K]
    (g : Chart false →ₐ[ℚ] R) (f : Chart true →ₐ[ℚ] R)
    (out : Chart false →ₐ[ℚ] R) (φ : R →ₐ[ℚ] K)
    (t : R) (ht : (1-g (x false)*f (x true))*t = 1)
    (hx : out (x false) = mixedX (g (x false)) (g (y false)) (f (x true)) (f (y true)) t)
    (hy : out (y false) = mixedY (g (x false)) (g (y false)) (f (x true)) (f (y true)) t) :
    ∃ k : φ (f (y true))^2 = φ (f (x true))*(1-φ (f (x true)))*(1-3*φ (f (x true))),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom out.toRingHom) ≫ legendreInl) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (φ.comp g))) +
          pointEquiv K (infinityPoint (φ (f (x true))) (φ (f (y true))) k)))).left := by
  let p := finiteEquiv K (φ.comp g)
  have ht' : (1-p.val.1*(φ.comp f) (x true))*φ t = 1 := by
    change (1-φ (g (x false))*φ (f (x true)))*φ t = 1
    simpa only [map_mul, map_sub, map_one] using congrArg φ ht
  obtain ⟨H,e⟩ := mixedLocalPointAdd p (φ.comp f) (φ t) ht'
  have eo : φ.comp out = chartEval false _ _ H := by
    apply chart_ext
    · change φ (out (x false)) = _
      rw [hx]
      simp [mixedX, p, finiteEquiv]
    · change φ (out (y false)) = _
      rw [hy]
      simp [mixedY, mixedX, p, finiteEquiv]
  have k : (φ.comp f) (y true)^2 =
      (φ.comp f) (x true)*(1-(φ.comp f) (x true))*(1-3*(φ.comp f) (x true)) := by
    have he := congrArg (φ.comp f) (chart_equation true)
    unfold x y
    simp [equation] at he
    first | exact he | linear_combination he | linear_combination -he
  refine ⟨k, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left)
    ((congrArg (fun r : Chart false →ₐ[ℚ] K => fieldChart r) eo).trans e)

end Q473.Legendre473.MixedOrigin