import ExactJoinTerminal19GreenbergFourth

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields CornerTransport Q473.Division Q473.GroupTheory Q473.Rank

theorem tower24_coverage
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s) :
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ ranks a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ slices a b k := by
  intro families ranks slices a b j
  obtain ⟨B,P,W,k,hk,F,mem,nz⟩ := ambient a b j
  exact ground_corner_tables j (tables a b) estimate W.variety
    ((GroundFactor.left P).trans (GroundFactor.first W)) F hk mem nz

#print axioms tower24_coverage
end Q473Plus.Effect.RankTables
