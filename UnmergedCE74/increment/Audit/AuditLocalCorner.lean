import TowerEnd24Coverage

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields CornerTransport Q473.Division Q473.GroupTheory Q473.Rank

/-- CE74, line 1623. Only the single input size 2g and degree d are used. -/
theorem audit_local_corner_coverage (g d rank : ℕ)
    (tables : (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ j : ProductEntry (2 * g) d,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s) :
    let family := cornerCatalog rank tables
    ∀ j : ProductEntry (2 * g) d, ∃ k ≤ family.sup Sigma.fst,
      ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ tableSlice family k := by
  intro family j
  obtain ⟨B, P, W, k, hk, F, mem, nz⟩ := ambient j
  exact ground_corner_tables j tables estimate W.variety
    ((GroundFactor.left P).trans (GroundFactor.first W)) F hk mem nz

#print axioms audit_local_corner_coverage
end Q473Plus.Effect.RankTables
