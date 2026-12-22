import Q473Plus.Effect.MarkedCoefficients
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety
variable {K : Type} [Field K] [NumberField K]
theorem fixed_cyclotomic {N : ℕ} (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (roots : ∀ z : AlgebraicClosure K, z^N = 1 → σ z = z)
    (x : AlgebraicClosure K)
    (hx : x ∈ IntermediateField.adjoin ℚ {z : AlgebraicClosure K | z^N = 1}) : σ x = x := by
  let F : IntermediateField ℚ (AlgebraicClosure K) := {
    carrier := {z | σ z = z}
    mul_mem' := fun {a b} ha hb => (map_mul σ a b).trans (congrArg₂ (· * ·) ha hb)
    add_mem' := fun {a b} ha hb => (map_add σ a b).trans (congrArg₂ (· + ·) ha hb)
    algebraMap_mem' := fun q => by simp
    inv_mem' := fun {a} ha => (map_inv₀ σ a).trans (congrArg Inv.inv ha)
  }
  have le : IntermediateField.adjoin ℚ {z : AlgebraicClosure K | z^N = 1} ≤ F :=
    IntermediateField.adjoin_le_iff.mpr (fun z hz => roots z hz)
  exact le hx
end Q473Plus.Effect.RankTables
