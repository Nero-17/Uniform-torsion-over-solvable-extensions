import Q473Plus.Effect.GroundDegree

namespace Q473Plus.Effect.GroundFactor
open Q473.Variety Q473.DepthBridge Q473.Main Q473.ModelBridge Q473.PrimeBridge CornerTransport RankTables

theorem product_bounds {K : Type} [Field K] [NumberField K]
    {A B T : AbelianVariety K} (P : BinaryProduct A B)
    (U : BinaryProduct P.variety T) (W : FinitePower U.variety 4)
    (analytic : GeometricUniformisation) (milne : MilneKInverse K)
    {k g rankCap : ℕ} (D : Coordinates (1 : groundOrder W.variety) k) (hs : k ≤ rankCap)
    (catalog : (s : ℕ) → Finset (ProductTable s)) (mem : regularCoefficients D ∈ catalog k)
    (nondeg : (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (hn : A.dim ≤ g) (f : GroundMap A B) (surj : Function.Surjective f.pts)
    [Finite f.pts.ker] :
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound rankCap g catalog) ∧
    (∃ n : ℕ, ∃ F : Coordinates (1 : groundOrder A) n,
      ⟨n,regularCoefficients F⟩ ∈ cornerCatalog rankCap catalog) ∧
    (∃ n : ℕ, ∃ F : Coordinates (1 : groundOrder B) n,
      ⟨n,regularCoefficients F⟩ ∈ cornerCatalog rankCap catalog) := by
  let common := (left U).trans (first W)
  exact ⟨bounded analytic milne D hs catalog mem nondeg estimate hn f surj
    ((left P).trans common) ((right P).trans common),
    catalog_cover D hs catalog mem nondeg estimate ((left P).trans common),
    catalog_cover D hs catalog mem nondeg estimate ((right P).trans common)⟩

end Q473Plus.Effect.GroundFactor
