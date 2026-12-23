import Mathlib

namespace Q473.CE74.DeltaBridgeIndex

theorem le_mul_index_sq {ι M : Type*} [Fintype ι] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (N : Submodule ℤ M) (c : Module.Basis ι ℤ N)
    (x : ℝ) (hx : 0 ≤ x) :
    x ≤ x * (Nat.card (M ⧸ N) : ℝ) ^ 2 := by
  letI : Module.Free ℤ M := Module.Free.of_basis b
  letI : Module.Finite ℤ M := Module.Finite.of_basis b
  have hr : Module.finrank ℤ N = Module.finrank ℤ M := by
    rw [Module.finrank_eq_card_basis c, Module.finrank_eq_card_basis b]
  letI : Finite (M ⧸ N) := Submodule.finiteQuotientOfFreeOfRankEq N hr
  have hn : 1 ≤ Nat.card (M ⧸ N) := Nat.card_pos
  have h : (1 : ℝ) ≤ (Nat.card (M ⧸ N) : ℝ) := by exact_mod_cast hn
  exact le_mul_of_one_le_right hx (one_le_pow₀ h)

end Q473.CE74.DeltaBridgeIndex
