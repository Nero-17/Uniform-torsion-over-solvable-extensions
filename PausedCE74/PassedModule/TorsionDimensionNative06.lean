import Mathlib

namespace Q473Plus.Lie.Grid.Model

theorem torsion_dimension_native06 {g r : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (torsion : ℕ → Type*) [∀ n, Fintype (torsion n)]
    (size : ∀ n, Fintype.card (torsion n) = 3^(2*g*n))
    (component : ∀ n, torsion n → C)
    (bound : ∀ n c, Fintype.card {x : torsion n // component n x = c} ≤
      3^(2*r*n)) : g ≤ r := by
  classical
  by_contra! h
  let n := Fintype.card C + 1
  have hh : 3^(2*g*n) ≤ Fintype.card C * 3^(2*r*n) := by
    rw [← size n, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (component n)),
      Fintype.card_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => bound n c)
  have he : 2*r*n + n ≤ 2*g*n := by
    have := Nat.mul_le_mul_right n (show 2*r+1 ≤ 2*g by omega)
    simpa [Nat.add_mul] using this
  have hp : 3^(2*r*n) * 3^n ≤ 3^(2*g*n) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  rw [Nat.mul_comm (Fintype.card C)] at hh
  have small : 3^n ≤ Fintype.card C :=
    Nat.le_of_mul_le_mul_left (hp.trans hh) (by positivity)
  have grow (k : ℕ) : k < 3^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have big := grow n
  unfold n at *
  omega

end Q473Plus.Lie.Grid.Model
