import Legendre473RefinedDeltaSpecPoint
import Legendre473RefinedCubicActual
import Legendre473RefinedSpecEval
import Legendre473InverseUnifiedPoint

namespace Q473.Legendre473
open scoped Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem refinedDeltaCubicOverlap473 (p q : Chart false →ₐ[ℚ] K)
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
    (cl : Spec.map (CommRingCat.ofHom c.toRingHom) ≫
      (refinedSpecSecond inversePairCubic sumPairDen ≫ refinedSpecFirst inversePairCubic) ≫
      Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom))
    (cr : Spec.map (CommRingCat.ofHom c.toRingHom) ≫
      (refinedSpecSecond inversePairCubic sumPairDen ≫ refinedSpecFirst inversePairCubic) ≫
      Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
      Spec.map (CommRingCat.ofHom q.toRingHom)) :
    ∃ (j e : K) (hj : (q (y false)-p (y false))*j = 1)
      (he : inversePairA (p (x false)) (q (x false))
        ((q (x false)-p (x false))*j)*e = 1),
      (fieldChart (inversePairEval p q j e hj he)).left =
        Spec.map (CommRingCat.ofHom c.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom RefinedCubicEval.output.toRingHom) ≫ legendreInr) := by
  obtain ⟨j,e,hj,he,h⟩ := refinedDeltaSpecPoint473 p q g hl hr
  have hp : c.comp RefinedCubicEval.left = p :=
    AlgHom.ext (refinedSpecRecover inversePairCubic sumPairDen c sumPairLeft p cl)
  have hq : c.comp RefinedCubicEval.right = q :=
    AlgHom.ext (refinedSpecRecover inversePairCubic sumPairDen c sumPairRight q cr)
  have hc := RefinedCubicEval.actualCubicSpec c
  rw [hp, hq] at hc
  refine ⟨j,e,hj,he,?_⟩
  rw [h, hc]

end Q473.Legendre473
