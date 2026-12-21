import Legendre473RefinedCubicActual
import Legendre473RefinedDeltaPoint

namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem refinedLastTwo (p q : Chart false →ₐ[ℚ] K)
    (hd : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away inversePairDX)))
    (hs : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away sumPairDen))) :
    ∃ r : Chart true →ₐ[ℚ] K,
      fieldChart r = fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K p)) +
         pointEquiv K (some (finiteEquiv K q)))) := by
  obtain ⟨d,z,hdz,g,hl,hr,hu,hv⟩ := refinedSpecEvalLift p q hd hs
  rcases hdz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨j,e,hj,he,h⟩ := refinedDeltaPoint p q g hl hr hu hv
    exact ⟨inversePairEval p q j e hj he,h⟩
  · have hp : g.comp RefinedCubicEval.left = p := AlgHom.ext hl
    have hq : g.comp RefinedCubicEval.right = q := AlgHom.ext hr
    refine ⟨g.comp RefinedCubicEval.output, ?_⟩
    apply Over.OverMorphism.ext
    have h := RefinedCubicEval.actualCubicSpec g
    rw [hp,hq,← Category.assoc,← Spec.map_comp] at h
    exact h

end Q473.Legendre473
