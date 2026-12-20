import ExactJoinEnd19Common
import MetricBettiGramTables

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge Q473.Polar Coleman CornerTransport Module

theorem end19_of_actual_markings {g d : ℕ} (count : ℕ → ℕ → ℕ)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ j : ProductEntry (2*g) d,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4), B.dim = j.variety.dim ∧ pp W.variety)
    (zero : ∀ t : ProductEntry 0 d,
      ∃ D : Coordinates (1 : groundOrder t.variety) 0,
        regularCoefficients D ∈ metricTables count 0 d 0)
    (marks : ∀ n, 0 < n → n ≤ 16*g → ∀ t : ProductEntry n d,
      t.variety.dim = n → pp t.variety →
      (∃ r : ↥(groundOrder t.variety) →+* Module.End ℤ (Fin (2*n) → ℤ),
        Function.Injective r) ∧ markedHomology t.variety (count n d)) :
    End19Models count (2*g) d := by
  intro j
  obtain ⟨B,P,W,hB,hpp⟩ := zarhin j
  refine ⟨B,P,W,hB,?_⟩
  have hd : W.variety.dim = 8*j.variety.dim := by rw [W.dim,P.dim,hB]; omega
  have hj := j.dimension
  by_cases h : W.variety.dim = 0
  · let t : ProductEntry 0 d := ⟨j.K,W.variety,h.le,j.degree⟩
    obtain ⟨D,hD⟩ := zero t
    refine ⟨0,Nat.zero_le _,D,?_⟩
    rw [h]
    exact hD
  · let t : ProductEntry W.variety.dim d := ⟨j.K,W.variety,le_rfl,j.degree⟩
    obtain ⟨⟨r,hr⟩,data⟩ := marks W.variety.dim (by omega) (by omega) t rfl hpp
    exact fixed_table_join W.variety (by omega) count d r (LinearEquiv.refl ℤ _) hr data

end Q473Plus.Effect.RankTables
