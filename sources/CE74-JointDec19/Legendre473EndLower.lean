import Legendre473CMBase
import Legendre473Lower

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem legendre473_lower_of_complex_end {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (analytic : GeometricUniformisation) (A : AbelianVariety ℚ)
    (c : Terminal21Coordinates A) (ι : AlgebraicClosure ℚ →+* ℂ)
    (singularModulus : legendre473_complexEnd A ι →
      IsIntegral ℤ (algebraMap ℚ ℂ terminal19Curve.j)) :
    ∃ i : Member g d, ∀ h : ℕ,
      Nonempty ((Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) ↪
        ↥(i.variety.fieldTorsion (solvableLayer i.K h))) := by
  apply legendre473_lower_all_layers hg hd analytic A c
  exact fun h => singularModulus (legendre473_cm_base A ι (c.dimension analytic) h)

end Q473Plus.Effect.RankTables
