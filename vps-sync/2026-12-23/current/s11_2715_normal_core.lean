import Mathlib

namespace Q473

theorem s11_2715_normal_core {G : Type*} [Group G] (A B C : Subgroup G)
    [A.FiniteIndex] [B.FiniteIndex] [C.FiniteIndex] :
    ∃ K : Subgroup G, K = (A ⊓ B ⊓ C).normalCore ∧ K.Normal ∧ K.FiniteIndex ∧
      K ≤ A ∧ K ≤ B ∧ K ≤ C ∧
      ∀ N : Subgroup G, N.Normal → N ≤ A → N ≤ B → N ≤ C → N ≤ K := by
  refine ⟨(A ⊓ B ⊓ C).normalCore, rfl, inferInstance, inferInstance, ?_⟩
  have h := (A ⊓ B ⊓ C).normalCore_le
  obtain ⟨hab, hc⟩ := le_inf_iff.mp h
  obtain ⟨ha, hb⟩ := le_inf_iff.mp hab
  refine ⟨ha, hb, hc, ?_⟩
  intro N hN hA hB hC
  exact Subgroup.normal_le_normalCore.mpr (le_inf (le_inf hA hB) hC)

end Q473
