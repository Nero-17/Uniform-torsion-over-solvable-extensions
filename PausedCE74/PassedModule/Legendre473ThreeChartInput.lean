import Legendre473SwapAtlas
import Legendre473Input2368ProductAtlas
namespace Q473.Legendre473
open Q473Plus.Lie Q473.Variety Q473.DepthBridge Q473.Main
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem input2368_three_charts473
    (finite : addition_chart_value (productAtlasOpen473 (false,false)))
    (mixed : addition_chart_value (productAtlasOpen473 (false,true)))
    (infinite : addition_chart_value (productAtlasOpen473 (true,true))) :
    ∃ (plus : pairOpenSource ⟶ fieldTarget) (ha : ActualPairAddition plus),
      (∀ other : pairOpenSource ⟶ fieldTarget, ActualPairAddition other → other = plus) ∧
      (actualPairVariety plus ha).dim = 1 ∧
      (actualPairVariety plus ha).obj = legendreObject ∧
      (∀ (g : ℕ) (P : FinitePower (actualPairVariety plus ha) g),
        (¬ NoGeometricCMFactor (actualPairVariety plus ha) →
          IsIntegral ℤ terminal19Curve.j) →
        terminal19Curve.j = (256 : ℚ) * 7 ^ 3 / 36 ∧ NoGeometricCMFactor P.variety) := by
  apply input2368_product_atlas473
  rintro ⟨b,c⟩
  cases b <;> cases c
  · exact finite
  · exact mixed
  · exact swapProductAtlas473 false true mixed
  · exact infinite

end Q473.Legendre473
