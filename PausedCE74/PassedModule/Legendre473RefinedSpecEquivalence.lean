import Legendre473RefinedSpecEval

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {L : Type} [Field L] [Algebra ℚ L]

theorem refinedSpecEquivalence473 (d z : sumPairRing)
    (g : refinedSecondRing d z →ₐ[ℚ] L)
    (i : Chart false →ₐ[ℚ] sumPairRing) (p : Chart false →ₐ[ℚ] L) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom) ↔
      g.comp (((refinedSecondMap d z).comp (refinedFirstMap d)).comp i) = p := by
  constructor
  · intro h
    exact AlgHom.ext (refinedSpecRecover d z g i p h)
  · intro h
    subst p
    rw [refinedSpecComposite, ← Spec.map_comp, ← Spec.map_comp]
    rfl

end Q473.Legendre473
