import Legendre473Input2368
import Legendre473PairHitsUnique

namespace Q473.Legendre473
open Q473Plus.Lie Q473.Variety Q473.DepthBridge Q473.Main
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem input2368_from_charts {ι : Type}
    (U : ι → pairOpenSource.left.Opens)
    (hits : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)),
      ∃ i, ∃ z : (fieldSource L).left,
        (prod.lift (fieldPoint p) (fieldPoint q)).left z ∈ U i)
    (charts : ∀ i, addition_chart_value (U i)) :
    ∃ (plus : pairOpenSource ⟶ fieldTarget) (ha : ActualPairAddition plus),
      (∀ other : pairOpenSource ⟶ fieldTarget, ActualPairAddition other → other = plus) ∧
      (actualPairVariety plus ha).dim = 1 ∧
      (actualPairVariety plus ha).obj = legendreObject ∧
      (∀ (g : ℕ) (P : FinitePower (actualPairVariety plus ha) g),
        (¬ NoGeometricCMFactor (actualPairVariety plus ha) →
          IsIntegral ℤ terminal19Curve.j) →
        terminal19Curve.j = (256 : ℚ) * 7 ^ 3 / 36 ∧ NoGeometricCMFactor P.variety) := by
  obtain ⟨plus, ha, hu⟩ := unique_addition_from_pair_hits U hits charts
  exact ⟨plus, ha, hu, actualPairVariety_dim plus ha, actualPairVariety_obj plus ha,
    fun _ P hcm => input2368_power_nonCM plus ha P hcm⟩

end Q473.Legendre473