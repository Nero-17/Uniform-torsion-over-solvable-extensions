import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem pathAppendBoundNative101 (ds es : List ℕ) (a b c : ℕ)
    (h₁ : a ≤ ds.prod * b) (h₂ : b ≤ es.prod * c) :
    a ≤ (ds ++ es).prod * c := by
  rw [List.prod_append, mul_assoc]
  exact h₁.trans (Nat.mul_le_mul_left _ h₂)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
