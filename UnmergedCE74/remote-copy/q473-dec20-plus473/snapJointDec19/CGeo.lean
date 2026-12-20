import TowerEnd24Coverage

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields CornerTransport Q473.Division Q473.GroupTheory Q473.Rank

theorem geometric_degree_coverage
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (g d r : ℕ) (hr : r ≤ 4 * g ^ 2)
    {G : Type} [Fintype G] (red : G ↪ (Fin r → Fin r → Fin 3)) :
    let b := d * 3 ^ (16 * g ^ 4)
    let family := cornerCatalog (rank g b) (tables g b)
    d * Fintype.card G ≤ b ∧
      ∀ j : ProductEntry g b, ∃ k ≤ family.sup Sigma.fst,
        ∃ E : Coordinates (1 : productOrder j) k,
          regularCoefficients E ∈ tableSlice family k := by
  intro b family
  refine ⟨Nat.mul_le_mul_left d ?_, tower24_coverage rank tables ambient estimate g b⟩
  calc
    Fintype.card G ≤ Fintype.card (Fin r → Fin r → Fin 3) :=
      Fintype.card_le_of_injective red red.injective
    _ = 3 ^ (r * r) := by simp [Fintype.card_fun, pow_mul]
    _ ≤ 3 ^ (16 * g ^ 4) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 3)
      exact (Nat.mul_le_mul hr hr).trans_eq (by ring)

#print axioms geometric_degree_coverage
end Q473Plus.Effect.RankTables
