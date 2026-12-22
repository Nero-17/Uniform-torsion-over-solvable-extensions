import AtlasDimensionReverse
import Q473Plus.Effect.GeometricLive
import Q473Plus.Effect.SmoothChartGate

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload MvPolynomial

theorem atlas_complex_two_points {b : ℕ} (E : List (Formula ℂ (Fin b)))
    (hp : (equationIdeal E).IsPrime) (hn : ¬ (equationIdeal E).IsMaximal) :
    ∃ x y : Fin b → ℂ, (∀ p ∈ E, chartExpression x p = 0) ∧
      (∀ p ∈ E, chartExpression y p = 0) ∧ ∃ i, x i ≠ y i := by
  obtain ⟨x, hx, y, hy, hne⟩ := Q473Plus.atlas_two_points_of_not_maximal
    (equationIdeal E) hp hn
  have solve : ∀ z ∈ zeroLocus ℂ (equationIdeal E), ∀ p ∈ E,
      chartExpression z p = 0 := by
    intro z hz p h
    rw [← expression_aeval]
    exact (mem_zeroLocus_iff.mp hz) (p.poly id) (Ideal.subset_span ⟨p, h, rfl⟩)
  refine ⟨x, y, solve x hx, solve y hy, ?_⟩
  by_contra! hall
  exact hne (funext hall)

#print axioms atlas_complex_two_points
end Q473Plus.Effect.Atlas.Query
