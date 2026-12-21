import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem pathBoundNative101 (r : ℕ → ℕ × ℕ) (n : ℕ) :
    ∃ m : ℕ, ∀ i < n, (r (i + 1)).2 ≤ m := by
  refine ⟨(Finset.range n).sup (fun i => (r (i + 1)).2), ?_⟩
  intro i hi
  exact Finset.le_sup (f := fun j => (r (j + 1)).2) (Finset.mem_range.mpr hi)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
