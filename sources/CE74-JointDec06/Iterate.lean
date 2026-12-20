import Mathlib

namespace Q473

open scoped commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def closedDerivedIterate (U : Subgroup G) : ℕ → Subgroup G
  | 0 => U
  | h + 1 => (⁅closedDerivedIterate U h, closedDerivedIterate U h⁆).topologicalClosure

theorem closedDerivedIterate_le (U : Subgroup G) (F : ℕ → Subgroup G)
    (closedF : ∀ n, IsClosed (F n : Set G))
    (step : ∀ n, ∀ x ∈ F n, ∀ y ∈ F n, ⁅x, y⁆ ∈ F (n + n))
    (r : ℕ) (initial : U ≤ F r) (h : ℕ) :
    closedDerivedIterate U h ≤ F (r * 2 ^ h) := by
  induction h with
  | zero => simpa [closedDerivedIterate] using initial
  | succ h ih =>
    rw [closedDerivedIterate, pow_succ, ← mul_assoc, mul_two]
    refine Subgroup.topologicalClosure_minimal _ ?_ (closedF _)
    exact Subgroup.commutator_le.mpr fun x hx y hy => step _ x (ih hx) y (ih hy)

end Q473

