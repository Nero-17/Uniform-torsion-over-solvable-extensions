import Mathlib

open Module

namespace Q473.S04_923_ChartUnion

theorem finite_of_chart_cover {K X ι : Type*} [Field K] [Fintype ι]
    (U : ι → Set X) (cover : ∀ x, ∃ i, x ∈ U i)
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [∀ i, Module.Finite K (A i)]
    (ev : ∀ i, U i ↪ (A i →ₐ[K] K)) :
    Finite X ∧ Nat.card X ≤ ∑ i, finrank K (A i) := by
  classical
  letI : ∀ i, Finite (U i) := fun i => Finite.of_injective (ev i) (ev i).injective
  letI : ∀ i, Fintype (U i) := fun i => Fintype.ofFinite (U i)
  let f : (Σ i, U i) → X := fun z => z.2.val
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := cover x
    exact ⟨⟨i, x, hi⟩, rfl⟩
  refine ⟨Finite.of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro i _
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective (ev i) (ev i).injective).trans
    (card_algHom_le_finrank K (A i) K)

end Q473.S04_923_ChartUnion
