import CGeo

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields CornerTransport Q473.Division Q473.GroupTheory Q473.Rank

theorem geometric_degree_of_reduction_kernel
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (g d r : ℕ) (hr : r ≤ 4 * g ^ 2)
    {Γ : Type} [Group Γ] (ρ : Γ →* (Matrix (Fin r) (Fin r) (ZMod 3))ˣ) :
    let b := d * 3 ^ (16 * g ^ 4)
    let family := cornerCatalog (rank g b) (tables g b)
    d * Nat.card (Γ ⧸ ρ.ker) ≤ b ∧
      ∀ j : ProductEntry g b, ∃ k ≤ family.sup Sigma.fst,
        ∃ E : Coordinates (1 : productOrder j) k,
          regularCoefficients E ∈ tableSlice family k := by
  classical
  let code : ZMod 3 ≃ Fin 3 := Fintype.equivFinOfCardEq (ZMod.card 3)
  let e := QuotientGroup.quotientKerEquivRange ρ
  let red : (Γ ⧸ ρ.ker) ↪ (Fin r → Fin r → Fin 3) :=
    { toFun := fun x i j => code ((e x).val.val i j)
      inj' := by
        intro x y h
        apply e.injective
        apply Subtype.ext
        apply Units.ext
        apply Matrix.ext
        intro i j
        exact code.injective (congrFun (congrFun h i) j) }
  letI := Fintype.ofInjective red red.injective
  rw [Nat.card_eq_fintype_card]
  exact geometric_degree_coverage rank tables ambient estimate g d r hr red

#print axioms geometric_degree_of_reduction_kernel
end Q473Plus.Effect.RankTables

