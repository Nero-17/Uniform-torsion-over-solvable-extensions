import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem lexCasesNative101 (c p : ℕ × ℕ)
    (h : Prod.Lex (· < ·) (· < ·) c p) :
    c.1 < p.1 ∨ (c.1 = p.1 ∧ c.2 < p.2) := by
  cases h <;> simp_all
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
