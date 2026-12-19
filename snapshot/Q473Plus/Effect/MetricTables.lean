import Q473Plus.Effect.ZeroTable
import Q473Plus.Effect.ProjectiveCover
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport
def metricTables (count : ℕ → ℕ → ℕ) (m d : ℕ) :=
  computedCatalog (Coleman.shortCap m (count m d)^2) (Coleman.shortCap m (count m d)^3)
theorem transport_metric_table (comparison : IntegralComparison)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {R : Type} [Ring R] (L : Subring R) (e : ↥(groundOrder A) ≃+* ↥L)
    {b : ℕ} (count : ℕ → ℕ → ℕ)
    (table : ∃ D : Coordinates (1 : L) (Module.finrank ℤ L.toAddSubgroup),
      regularCoefficients D ∈ metricTables count A.dim b (Module.finrank ℤ L.toAddSubgroup)) :
    ∃ k ≤ 4*A.dim^2, ∃ D : Coordinates (1 : groundOrder A) k,
      regularCoefficients D ∈ metricTables count A.dim b k := by
  obtain ⟨D,hD⟩ := table
  have r : Module.finrank ℤ ↥(groundOrder A) = Module.finrank ℤ L.toAddSubgroup :=
    e.toAddEquiv.toIntLinearEquiv.finrank_eq
  refine ⟨_,?_,pullCoordinates e D,?_⟩
  · rw [← r,show 4*A.dim^2 = (2*A.dim)^2 by ring]
    exact (ground_free_rank comparison A).2.2
  · rwa [pull_table]

theorem all_metric_tables (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        ∃ k ≤ 4*W.variety.dim^2, ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ metricTables count W.variety.dim b k)
    (a b : ℕ) (j : ProductEntry a b) :
    ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
      (W : FinitePower P.variety 4) (k : ℕ), k ≤ fourthRank (fun m _ => 4*m^2) a b ∧
      ∃ D : Coordinates (1 : groundOrder W.variety) k,
        regularCoefficients D ∈ fourthTables (metricTables count) a b k ∧
          (tableTrace (regularCoefficients D)).det ≠ 0 := by
  by_cases h : 0 < j.variety.dim
  · obtain ⟨B,hB,P,W,k,hk,D,mem⟩ := positive a b j h
    obtain ⟨le,hit,reg⟩ := fourth_tables comparison ss (fun m _ => 4*m^2)
      (metricTables count) hB P W (b := b) j.dimension D hk mem
    exact ⟨B,P,W,k,le,D,hit,reg⟩
  · have hz := Nat.eq_zero_of_not_pos h
    let geom := products_of_comparison comparison.integral
    obtain ⟨P⟩ := geom.prod j.variety j.variety
    obtain ⟨W⟩ := geom.power P.variety 4 (by decide)
    have hw : W.variety.dim = 0 := by rw [W.dim,P.dim,hz]
    obtain ⟨D,mem⟩ := zero_table comparison.integral W.variety hw
      (Coleman.shortCap W.variety.dim (count W.variety.dim b)^2)
      (Coleman.shortCap W.variety.dim (count W.variety.dim b)^3)
    obtain ⟨le,hit,reg⟩ := fourth_tables comparison ss (fun m _ => 4*m^2)
      (metricTables count) rfl P W (b := b) j.dimension D (Nat.zero_le _) mem
    exact ⟨j.variety,P,W,0,le,D,hit,reg⟩
end Q473Plus.Effect.RankTables
