import Legendre473FinitePairFourCover
import Legendre473RefinedInverseCover

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry

theorem finite_pair_refined_unit_ideal :
    Ideal.span (Set.range (fourPrincipalElement inversePairDX sumPairDen
      (inverseRefinedDen inversePairDelta inversePairDX)
      (inverseRefinedDen inversePairCubic sumPairDen))) = ⊤ :=
  fourPrincipalSpan (R := sumPairRing) inversePairDX sumPairDen
    (inverseRefinedDen inversePairDelta inversePairDX)
    (inverseRefinedDen inversePairCubic sumPairDen) inverse_refined_cover

def finitePairRefinedOpenCover : (Spec (CommRingCat.of sumPairRing)).OpenCover :=
  fourPrincipalCover inversePairDX sumPairDen
    (inverseRefinedDen inversePairDelta inversePairDX)
    (inverseRefinedDen inversePairCubic sumPairDen)
    finite_pair_refined_unit_ideal

end Q473.Legendre473
