import Legendre473RefinedDeltaCubicOverlap
namespace Q473.Legendre473
open scoped Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem samePairOverlap102 (p q : Chart false →ₐ[ℚ] K)
    (g : refinedSecondRing inversePairDelta inversePairDX →ₐ[ℚ] K)
    (hl : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond inversePairDelta inversePairDX ≫ refinedSpecFirst inversePairDelta) ≫
      Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom))
    (hr : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond inversePairDelta inversePairDX ≫ refinedSpecFirst inversePairDelta) ≫
      Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
      Spec.map (CommRingCat.ofHom q.toRingHom)) 
    (c : RefinedCubicEval.Source →ₐ[ℚ] K)
    (same : Spec.map (CommRingCat.ofHom c.toRingHom) ≫
      (refinedSpecSecond inversePairCubic sumPairDen ≫ refinedSpecFirst inversePairCubic) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond inversePairDelta inversePairDX ≫ refinedSpecFirst inversePairDelta)) :
    ∃ (j e : K) (hj : (q (y false)-p (y false))*j = 1)
      (he : inversePairA (p (x false)) (q (x false))
        ((q (x false)-p (x false))*j)*e = 1),
      (fieldChart (inversePairEval p q j e hj he)).left =
        Spec.map (CommRingCat.ofHom c.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom RefinedCubicEval.output.toRingHom) ≫ legendreInr) := by
  apply refinedDeltaCubicOverlap473 p q g hl hr c
  · rw [← Category.assoc, same, Category.assoc]
    exact hl
  · rw [← Category.assoc, same, Category.assoc]
    exact hr

end Q473.Legendre473
