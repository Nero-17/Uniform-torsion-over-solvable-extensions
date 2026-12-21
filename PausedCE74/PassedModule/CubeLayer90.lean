import Mathlib

namespace Q473Plus.Lie.Grid.Model

theorem cube_layer90 {R : Type*} [Ring R] (A X : R) (n : ℕ) (hn : 1 ≤ n)
    (h : A = 1 + (3:R)^n * X) :
    ∃ Y : R, A^3 = 1 + (3:R)^(n+1) * Y ∧ ∃ Z : R, Y = X + 3 * Z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hc : Commute ((3:R)^k) X := by
    have h3 : Commute (3:R) X := by
      show (3:R) * X = X * 3
      noncomm_ring
    exact h3.pow_left k
  refine ⟨X + 3 * ((3:R)^k * X^2 + ((3:R)^k)^2 * X^3), ?_, _, rfl⟩
  rw [h, pow_succ (3:R) (k+1), pow_succ (3:R) k]
  generalize (3:R)^k = t at hc ⊢
  calc
    _ = 1 + 9 * (t * X) + 27 * (t * X)^2 + 27 * (t * X)^3 := by noncomm_ring
    _ = _ := by
      rw [hc.mul_pow, hc.mul_pow]
      noncomm_ring

theorem cube_iter90 {R : Type*} [Ring R] (A X : R) (n : ℕ) (hn : 1 ≤ n)
    (h : A = 1 + (3:R)^n * X) (a : ℕ) :
    ∃ Y : R, A^(3^a) = 1 + (3:R)^(n+a) * Y ∧ ∃ Z : R, Y = X + 3 * Z := by
  induction a with
  | zero => exact ⟨X, by simpa using h, 0, by simp⟩
  | succ a ih =>
    obtain ⟨Y,hY,Z,hZ⟩ := ih
    obtain ⟨W,hW,V,hV⟩ := cube_layer90 _ Y (n+a) (by omega) hY
    refine ⟨W, ?_, Z+V, ?_⟩
    · rw [pow_succ (3:ℕ) a, pow_mul]
      exact hW
    · rw [hV,hZ,mul_add,add_assoc]

theorem cube_first90 {R S : Type*} [Ring R] [Ring S] (ρ : R →+* S)
    (h3 : (3:S) = 0) (A X : R) (n : ℕ) (hn : 1 ≤ n)
    (h : A = 1 + (3:R)^n * X) (a : ℕ) :
    ∃ Y : R, A^(3^a) = 1 + (3:R)^(n+a) * Y ∧ ρ Y = ρ X := by
  obtain ⟨Y,e,Z,rfl⟩ := cube_iter90 A X n hn h a
  have hρ : ρ (3:R) = (3:S) := by exact map_ofNat ρ 3
  exact ⟨_,e,by rw [map_add, map_mul, hρ, h3, zero_mul, add_zero]⟩

end Q473Plus.Lie.Grid.Model

