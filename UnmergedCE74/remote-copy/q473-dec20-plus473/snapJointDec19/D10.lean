import Mathlib

namespace Q473Plus.Effect.RankTables

open Matrix

noncomputable def orderGridMaximum {ι : Type} (orders : Finset ι)
    (r m : ι → ℕ) (T : ∀ i, Fin (m i) → Matrix (Fin (r i)) (Fin (r i)) ℤ) : ℕ :=
  max 1 (orders.sup fun i =>
    Finset.univ.sup fun u : Fin (m i) → Fin (r i + 1) =>
      (Matrix.det (∑ j, ((u j).val : ℤ) • T i j)).natAbs)

theorem orderGridMaximum_le_iff {ι : Type} (orders : Finset ι)
    (r m : ι → ℕ) (T : ∀ i, Fin (m i) → Matrix (Fin (r i)) (Fin (r i)) ℤ)
    (D : ℕ) :
    orderGridMaximum orders r m T ≤ D ↔
      1 ≤ D ∧ ∀ i ∈ orders, ∀ u : Fin (m i) → Fin (r i + 1),
        (Matrix.det (∑ j, ((u j).val : ℤ) • T i j)).natAbs ≤ D := by
  simp only [orderGridMaximum, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies]

end Q473Plus.Effect.RankTables
