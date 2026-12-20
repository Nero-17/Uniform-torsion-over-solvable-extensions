import MetricGramBridge
import Q473Plus.Effect.MarkedIsogeny

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport
open Q473.Polar Coleman Matrix

theorem fixed_table_isogeny_degree (ss : GroundSemisimplicity)
    (analytic : GeometricUniformisation) (cube : CubeMinimaReference)
    (count : ℕ → ℕ → ℕ) {g d : ℕ} {K : Type} [Field K] [NumberField K]
    (milne : MilneKInverse K)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (hP : P.variety.dim ≤ 2*g) (ha : A.dim ≤ g)
    {C : AbelianVariety K} (hC : C.dim = P.variety.dim)
    (U : BinaryProduct P.variety C) (W : FinitePower U.variety 4)
    (covered : fixedTableCoverage W.variety count d)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    ∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d) := by
  obtain ⟨k,hk,D,mem⟩ := covered
  obtain ⟨le,hit,reg⟩ := fourth_tables
    (analytic_from_geometric_uniformisation analytic).1 ss (fun m _ => 4*m^2)
    (metricTables count) hC U W (b := d) hP D hk mem
  exact (GroundFactor.product_bounds P U W analytic milne D le
    (fourthTables (metricTables count) (2*g) d) hit reg (volume_of_cube cube k) ha f hf).1

end Q473Plus.Effect.RankTables
