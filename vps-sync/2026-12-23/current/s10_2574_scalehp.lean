import Mathlib

namespace Q473.CE74.Scale2574
open Polynomial Module Filter

theorem scale_dimensions (k : ℕ) (hk : 0 < k) (d dk : ℕ → ℕ)
    (reindex : ∀ n, dk n = d (k * n)) (P Q : Polynomial ℚ)
    (hp : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = (d n : ℚ))
    (hq : ∀ᶠ n : ℕ in atTop, Q.eval (n : ℚ) = (dk n : ℚ)) :
    Q = P.comp (C (k : ℚ) * X) ∧ Q.natDegree = P.natDegree := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.and hq)
  have heq : Q = P.comp (C (k : ℚ) * X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    let j : ℕ → ℚ := fun n => ((N + n : ℕ) : ℚ)
    have hj : Function.Injective j := by
      intro m n he
      change ((N + m : ℕ) : ℚ) = ((N + n : ℕ) : ℚ) at he
      exact Nat.add_left_cancel (Nat.cast_injective he)
    apply (Set.infinite_range_of_injective hj).mono
    rintro _ ⟨m, rfl⟩
    have hn : N ≤ N + m := Nat.le_add_right _ _
    have hkn : N ≤ k * (N + m) := hn.trans (Nat.le_mul_of_pos_left _ hk)
    change Q.eval ((N + m : ℕ) : ℚ) = (P.comp (C (k : ℚ) * X)).eval ((N + m : ℕ) : ℚ)
    rw [eval_comp, eval_mul, eval_C, eval_X, ← Nat.cast_mul, (hN _ hkn).1,
      (hN _ hn).2, reindex]
  refine ⟨heq, ?_⟩
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hc : C (k : ℚ) ≠ 0 := by simpa using hkq
  rw [heq, natDegree_comp, natDegree_mul hc X_ne_zero, natDegree_C, natDegree_X,
    zero_add, mul_one]

theorem scale_sections {K : Type*} [Field K] (k : ℕ) (hk : 0 < k)
    (V W : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]
    (transport : ∀ n, W n ≃ₗ[K] V (k * n)) (P Q : Polynomial ℚ)
    (hp : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = (finrank K (V n) : ℚ))
    (hq : ∀ᶠ n : ℕ in atTop, Q.eval (n : ℚ) = (finrank K (W n) : ℚ)) :
    Q = P.comp (C (k : ℚ) * X) ∧ Q.natDegree = P.natDegree :=
  scale_dimensions k hk (fun n => finrank K (V n)) (fun n => finrank K (W n))
    (fun n => (transport n).finrank_eq) P Q hp hq
end Q473.CE74.Scale2574
