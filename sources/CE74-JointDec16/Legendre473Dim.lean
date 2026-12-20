import Legendre473DimCover
import Legendre473DimChart
import Legendre473GlueScheme

open AlgebraicGeometry
namespace Q473.Legendre473

theorem legendre_chart_dim (b : Bool) :
    topologicalKrullDim (Spec (CommRingCat.of (Chart b))) = 1 :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Chart b)).trans (chart_dim b)

theorem legendre_dim : topologicalKrullDim legendreScheme = 1 :=
  dim_two_opens legendreInl legendreInr legendre_jointly_surjective
    (legendre_chart_dim false) (legendre_chart_dim true)

end Q473.Legendre473
