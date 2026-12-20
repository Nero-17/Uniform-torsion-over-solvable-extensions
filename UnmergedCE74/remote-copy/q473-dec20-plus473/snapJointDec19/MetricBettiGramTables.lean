import MetricGramBridge
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.Polar Module Q473Plus.Effect.Coleman Matrix
open CornerTransport

theorem metric_betti_gram_tables {K : Type} [Field K] [NumberField K]
    (X : AbelianVariety K) (hm : 0 < X.dim) (count : ℕ → ℕ → ℕ) (d : ℕ)
    {T U : Type} [AddCommGroup T] [AddCommGroup U] [Module ℝ U]
    (r : ↥(groundOrder X) →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin (2*X.dim) → ℤ)) (inc : T →+ U)
    (realOp : ↥(groundOrder X) →+* Module.End ℝ U) (realOpInj : Function.Injective realOp)
    (h : ∀ z t, inc (r z t) = realOp z (inc t))
    (full : Submodule.span ℝ (Set.range inc) = ⊤)
    (data : markedHomology X (count X.dim d)) : fixedTableCoverage X count d := by
  refine fixed_table_join X hm count d r b ?_ data
  intro z w hzw
  apply realOpInj
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range inc) := by
    rw [full]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      rw [← h z t, ← h w t, hzw]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]
#print axioms metric_betti_gram_tables
end Q473Plus.Effect.RankTables
