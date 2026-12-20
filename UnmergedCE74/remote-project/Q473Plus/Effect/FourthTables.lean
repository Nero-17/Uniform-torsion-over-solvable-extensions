import Q473Plus.Effect.GroundTableRegular
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge CornerTransport
def fourthRank (rank : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  (Finset.range (a+1)).sup fun n => rank (8*n) b
def fourthTables (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s)) (a b s : ℕ) :=
  (Finset.range (a+1)).biUnion fun n => tables (8*n) b s

theorem fourth_tables (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K}
    (hB : B.dim = A.dim) (P : BinaryProduct A B) (W : FinitePower P.variety 4)
    {a b : ℕ} (ha : A.dim ≤ a)
    {k : ℕ} (D : Coordinates (1 : groundOrder W.variety) k)
    (hk : k ≤ rank W.variety.dim b)
    (h : regularCoefficients D ∈ tables W.variety.dim b k) :
    k ≤ fourthRank rank a b ∧ regularCoefficients D ∈ fourthTables tables a b k ∧
      (tableTrace (regularCoefficients D)).det ≠ 0 := by
  have hw : W.variety.dim = 8*A.dim := by rw [W.dim,P.dim,hB]; omega
  rw [hw] at hk h
  have mem := Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
  exact ⟨Finset.le_sup_of_le mem hk,Finset.mem_biUnion.mpr ⟨_,mem,h⟩,
    ground_table_regular comparison ss W.variety D⟩
end Q473Plus.Effect.RankTables
