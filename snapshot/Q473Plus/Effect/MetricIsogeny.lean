import Q473Plus.Effect.MetricTables
import Q473Plus.Effect.GroundProduct

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport

theorem metric_isogeny_degree (comparison : ComplexComparisonAll)
    (ss : GroundSemisimplicity) (analytic : GeometricUniformisation)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        ∃ k ≤ 4*W.variety.dim^2, ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ metricTables count W.variety.dim b k)
    {g d : ℕ} {K : Type} [Field K] [NumberField K]
    (milne : MilneKInverse K) (hd : Module.finrank ℚ K ≤ d)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (hP : P.variety.dim ≤ 2*g) (ha : A.dim ≤ g)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    ∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d) := by
  let j : ProductEntry (2*g) d := ⟨K,P.variety,hP,hd⟩
  obtain ⟨T,U,W,k,hk,D,mem,nd⟩ :=
    all_metric_tables comparison ss count positive (2*g) d j
  exact (GroundFactor.product_bounds P U W analytic milne D hk
    (fourthTables (metricTables count) (2*g) d) mem nd (estimate k) ha f hf).1

end Q473Plus.Effect.RankTables

