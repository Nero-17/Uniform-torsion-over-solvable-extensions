import Q473VolumeLayerRestrictScalars

namespace Q473Plus.Cad
open Module

theorem volume_residue_layer_weight {K L : Type} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (e N : ℕ)
    (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module L (V j)]
    [∀ j, Module K (V j)] [∀ j, IsScalarTower K L (V j)]
    (res : ∀ j, j < e → V j ≃ₗ[L] L) :
    (∑ j ∈ Finset.range (min e N), finrank K (V j)) = min e N * finrank K L ∧
    (e ≤ N → (∑ j ∈ Finset.range (min e N), finrank K (V j)) =
      e * finrank K L) := by
  have h : (∑ j ∈ Finset.range (min e N), finrank K (V j)) =
      min e N * finrank K L := by
    calc
      _ = ∑ _j ∈ Finset.range (min e N), finrank K L := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact ((res j (lt_of_lt_of_le (Finset.mem_range.mp hj)
          (min_le_left e N))).restrictScalars K).finrank_eq
      _ = _ := by simp
  exact ⟨h, fun hN => h.trans (congrArg (fun a => a * finrank K L) (min_eq_left hN))⟩

end Q473Plus.Cad