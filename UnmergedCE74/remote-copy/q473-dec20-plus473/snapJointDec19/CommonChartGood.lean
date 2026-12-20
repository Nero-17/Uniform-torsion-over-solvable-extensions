import CommonChartRank
import AtlasStrat23FiniteType
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked MvPolynomial
variable {K B T : Type} [Field K] [Finite B] [Finite T]
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
theorem chartGood (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (promise : (chartFamily E g).FibreAt ℂ) :
    Strat22.Good (chartFamily E g) := by
  apply chartRank E g promise
  · change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))))
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  · change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Strat22.chartBaseMap E g).toRingHom))
    exact HasRingHomProperty.Spec_iff.mpr (Strat22.chart_finite_type E g)
#print axioms chartGood
end Q473Plus.Effect.FiniteProof.Strat23Support
