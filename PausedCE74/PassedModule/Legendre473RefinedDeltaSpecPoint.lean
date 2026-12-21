import Legendre473ActualDeltaSolution
import Legendre473RefinedCubicActual
import Legendre473RefinedSpecEval
import Legendre473InverseUnifiedPoint

namespace Q473.Legendre473
open scoped Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem refinedDeltaSpecPoint473 (p q : Chart false →ₐ[ℚ] K)
    (g : refinedSecondRing inversePairDelta inversePairDX →ₐ[ℚ] K)
    (hl : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond inversePairDelta inversePairDX ≫ refinedSpecFirst inversePairDelta) ≫
      Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom))
    (hr : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond inversePairDelta inversePairDX ≫ refinedSpecFirst inversePairDelta) ≫
      Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
      Spec.map (CommRingCat.ofHom q.toRingHom)) :
    ∃ (j e : K) (hj : (q (y false)-p (y false))*j = 1)
      (he : inversePairA (p (x false)) (q (x false))
        ((q (x false)-p (x false))*j)*e = 1),
      fieldChart (inversePairEval p q j e hj he) =
        fieldPoint ((pointEquiv K).symm
          (pointEquiv K (some (finiteEquiv K p)) +
           pointEquiv K (some (finiteEquiv K q)))) := by
  let f := (g.comp (refinedSecondMap inversePairDelta inversePairDX)).comp
    (refinedFirstMap inversePairDelta)
  have l (a) : f (sumPairLeft a) = p a :=
    refinedSpecRecover _ _ g sumPairLeft p hl a
  have r (a) : f (sumPairRight a) = q a :=
    refinedSpecRecover _ _ g sumPairRight q hr a
  obtain ⟨j, e, hj, he, _⟩ := actualDeltaSolution473 g
  have dy : f inversePairDelta = q (y false)-p (y false) := by
    unfold inversePairDelta
    rw [map_sub, r, l]
  have dx : f inversePairDX = q (x false)-p (x false) := by
    unfold inversePairDX
    rw [map_sub, r, l]
  change f inversePairDelta * j = 1 at hj
  change (1 + (4 - f (sumPairLeft (x false)) - f (sumPairRight (x false))) *
    (f inversePairDX * j)^2) * e = 1 at he
  rw [dy] at hj
  rw [l, r, dx] at he
  exact ⟨j, e, hj, he, inverseUnifiedPoint p q j e hj he⟩

end Q473.Legendre473