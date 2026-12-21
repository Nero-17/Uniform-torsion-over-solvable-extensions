import Legendre473MixedOrigin
import Legendre473BaseEquiv

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open CategoryTheory AlgebraicGeometry MvPolynomial

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {K : Type} [Field K] [Algebra ℚ K]

theorem mixedSpec_at_origin (a b u v t : R)
    (ht : (1-a*u)*t = 1)
    (h : aeval ![mixedX a b u v t, mixedY a b u v t] (equation false) = 0)
    (φ : R →ₐ[ℚ] K) (p : FinitePoint K)
    (ha : φ a = p.val.1) (hb : φ b = p.val.2)
    (hu : φ u = 0) (hv : φ v = 0) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom
        (chartEval false (mixedX a b u v t) (mixedY a b u v t) h).toRingHom) ≫
        legendreIn false) = (fieldPoint (some p)).left := by
  have ht' : φ t = 1 := by simpa [hu] using congrArg φ ht
  have he : φ.comp (chartEval false (mixedX a b u v t) (mixedY a b u v t) h) =
      (finiteEquiv K).symm p := by
    apply (finiteEquiv K).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · change φ (chartEval false _ _ h (x false)) = p.val.1
      simp [mixedX, numerator, hu, hv, ht', ha]
    · change φ (chartEval false _ _ h (y false)) = p.val.2
      have htwo : φ (2 : R) = (2 : K) := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      simp [mixedY, vertical, hu, hv, ht', hb, htwo] <;> ring
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    (φ.comp (chartEval false (mixedX a b u v t) (mixedY a b u v t) h)).toRingHom) ≫
      legendreIn false = _
  rw [he]
  rfl

theorem mixedField_origin (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K)
    (hx : f (x true) = 0) :
    ∃ h : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) 1,
        mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) 1] (equation false) = 0,
      fieldChart (chartEval false _ _ h) = fieldPoint (some p) := by
  obtain ⟨h₁, h₂⟩ := infinity_chart_section p f hx
  rw [h₁, h₂]
  exact ⟨finitePoint_relation p, rfl⟩

end Q473.Legendre473.MixedOrigin
