import MetricBettiGramTables
import CGeo
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.Polar Module Q473Plus.Effect.Coleman Matrix
open CornerTransport Q473.Rank Q473.Division Q473.Fields Q473.GroupTheory

theorem audit09_betti_regular_disc {K : Type} [Field K] [NumberField K]
    (X : AbelianVariety K) (hm : 0 < X.dim) (count : ℕ → ℕ → ℕ) (d : ℕ)
    {T U : Type} [AddCommGroup T] [AddCommGroup U] [Module ℝ U]
    (r : ↥(groundOrder X) →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin (2*X.dim) → ℤ)) (inc : T →+ U)
    (realOp : ↥(groundOrder X) →+* Module.End ℝ U) (realOpInj : Function.Injective realOp)
    (h : ∀ z t, inc (r z t) = realOp z (inc t))
    (full : Submodule.span ℝ (Set.range inc) = ⊤)
    (data : markedHomology X (count X.dim d)) :
    ∃ k ≤ 4*X.dim^2, ∃ D : Coordinates (1 : groundOrder X) k,
      regularCoefficients D ∈ metricTables count X.dim d k ∧
      (tableTrace (regularCoefficients D)).det.natAbs ≤
        (metricTables count X.dim d k).sup (fun t => (tableTrace t).det.natAbs) := by
  classical
  obtain ⟨k,hk,D,hD⟩ := metric_betti_gram_tables X hm count d r b inc realOp realOpInj h full data
  exact ⟨k,hk,D,hD,Finset.le_sup (f := fun t : ProductTable k => (tableTrace t).det.natAbs) hD⟩

#print axioms audit09_betti_regular_disc
end Q473Plus.Effect.RankTables
