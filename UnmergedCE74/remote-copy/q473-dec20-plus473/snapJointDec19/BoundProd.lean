import ExactJoinTerminal19GreenbergEnvelope

namespace Q473Plus.Lie
open Greenberg Grid.Model Q473.Main

theorem tower53_bound_prod (g P : ℕ) (e : ℕ → ℕ) :
    torsionBound g P e =
      ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ (2 * g * e p) := by
  rfl

theorem tower53_bound_prod_pow (g P : ℕ) (e : ℕ → ℕ) :
    torsionBound g P e =
      (∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ e p) ^ (2 * g) := by
  rw [tower53_bound_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, Nat.mul_comm (e p)]

end Q473Plus.Lie
