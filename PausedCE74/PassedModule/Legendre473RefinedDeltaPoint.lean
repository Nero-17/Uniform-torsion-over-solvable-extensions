import Legendre473RefinedSpecEval
import Legendre473InverseUnifiedPoint

namespace Q473.Legendre473
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem refinedDeltaPoint (p q : Chart false →ₐ[ℚ] K)
    (g : refinedSecondRing inversePairDelta inversePairDX →ₐ[ℚ] K)
    (hl : ∀ a, g (refinedSecondMap inversePairDelta inversePairDX
      (refinedFirstMap inversePairDelta (sumPairLeft a))) = p a)
    (hr : ∀ a, g (refinedSecondMap inversePairDelta inversePairDX
      (refinedFirstMap inversePairDelta (sumPairRight a))) = q a)
    (hu : ∃! u : K, g (refinedSecondMap inversePairDelta inversePairDX
      (refinedFirstMap inversePairDelta inversePairDelta)) * u = 1)
    (hv : ∃! v : K, g (refinedSecondMap inversePairDelta inversePairDX
      (refinedNormalNum inversePairDelta inversePairDX)) * v = 1) :
    ∃ (j e : K) (hj : (q (y false)-p (y false))*j = 1)
      (he : inversePairA (p (x false)) (q (x false))
        ((q (x false)-p (x false))*j)*e = 1),
      fieldChart (inversePairEval p q j e hj he) =
        fieldPoint ((pointEquiv K).symm
          (pointEquiv K (some (finiteEquiv K p)) +
           pointEquiv K (some (finiteEquiv K q)))) := by
  let f := (g.comp (refinedSecondMap inversePairDelta inversePairDX)).comp
    (refinedFirstMap inversePairDelta)
  have l (a) : f (sumPairLeft a) = p a := hl a
  have r (a) : f (sumPairRight a) = q a := hr a
  obtain ⟨j, e, hj, he, _⟩ := refinedDeltaNormalize g hu hv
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