import MetricProductEntry

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport Q473.Polar Coleman Matrix
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank

theorem monoModelTwoEntry (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (a b : ℕ) (j : ProductEntry a b)
    (zarhin : 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4), pp W.variety)
    (cover : ∀ t : ProductEntry (8*a) b, 0 < t.variety.dim →
      pp t.variety → fixedTableCoverage t.variety count b) :
    ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
      (W : FinitePower P.variety 4) (k : ℕ), k ≤ fourthRank (fun m _ => 4*m^2) a b ∧
      ∃ D : Coordinates (1 : groundOrder W.variety) k,
        regularCoefficients D ∈ fourthTables (metricTables count) a b k ∧
          (tableTrace (regularCoefficients D)).det ≠ 0 := by
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  by_cases h : 0 < j.variety.dim
  · obtain ⟨B,hB,P,W,hpp⟩ := zarhin h
    have hd : W.variety.dim = 8*j.variety.dim := by rw [W.dim,P.dim,hB]; omega
    have bound : W.variety.dim ≤ 8*a := hd.le.trans (Nat.mul_le_mul_left _ j.dimension)
    let entry : ProductEntry (8*a) b := ⟨j.K,W.variety,bound,j.degree⟩
    obtain ⟨k,hk,D,mem⟩ := cover entry (show 0 < W.variety.dim by omega) hpp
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

#print axioms monoModelTwoEntry
end Q473Plus.Effect.RankTables
