import Mathlib
open Polynomial Filter
namespace Q473Plus.Cad

private theorem volume_diff_poly_ext (p q : Polynomial ℝ)
    (h : ∀ᶠ k : ℕ in atTop, p.eval (k : ℝ) = q.eval (k : ℝ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_not_bddAbove
  rintro ⟨z, hz⟩
  obtain ⟨N, hN⟩ := exists_nat_gt z
  obtain ⟨k, hk, he⟩ := ((eventually_ge_atTop N).and h).exists
  apply (hN.trans_le (show (N : ℝ) ≤ k by exact_mod_cast hk)).not_ge
  apply hz
  exact he

private theorem volume_diff_step (r : ℕ) (p q : Polynomial ℝ)
    (bound : p.natDegree ≤ r + 1)
    (step : p.comp (X + 1) - p = q.comp (X + 1)) :
    q.coeff r = p.coeff (r+1) * (r+1 : ℝ) := by
  induction r generalizing p q with
  | zero =>
    have linear : p = C (p.coeff 0) + C (p.coeff 1) * X := by
      ext j
      match j with
      | 0 => simp
      | 1 => simp
      | j+2 =>
        rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+2 by omega)]
        simp [coeff_X]
    have h := congrArg (Polynomial.eval (-1 : ℝ)) step
    rw [eval_sub, eval_comp, eval_comp, eval_add, eval_X, eval_one, neg_add_cancel] at h
    have diff : p.eval 0 - p.eval (-1) = p.coeff 1 := by
      conv => lhs; rw [linear]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      ring
    rw [diff] at h
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h.symm
  | succ r ih =>
    have h := congrArg (fun f : Polynomial ℝ => derivative f) step
    simp only [map_sub, derivative_comp, map_add, derivative_X,
      derivative_one, add_zero, one_mul, mul_one] at h
    have hd : (derivative p).natDegree ≤ r + 1 :=
      (natDegree_derivative_le p).trans (by omega)
    have hh := ih (derivative p) (derivative q) hd h
    rw [coeff_derivative, coeff_derivative] at hh
    apply mul_right_cancel₀ (show (r : ℝ) + 1 ≠ 0 by positivity)
    push_cast at hh ⊢
    linear_combination hh

theorem volume_diff_intersection (r : ℕ) (p : ℕ → Polynomial ℝ)
    (bound : ∀ i ≤ r, (p i).natDegree ≤ r - i)
    (chain : ∀ i < r, ∀ᶠ k : ℕ in atTop,
      (p i).eval ((k : ℝ)+1) - (p i).eval (k : ℝ) = (p (i+1)).eval ((k : ℝ)+1))
    (value : ℝ) (last : ∀ᶠ k : ℕ in atTop, (p r).eval (k : ℝ) = value) :
    (r.factorial : ℝ) * (p 0).coeff r = value := by
  induction r generalizing p with
  | zero =>
    have h := volume_diff_poly_ext (p 0) (C value) (by simpa using last)
    simp [h]
  | succ r ih =>
    have h := volume_diff_poly_ext ((p 0).comp (X + 1) - p 0)
      ((p 1).comp (X + 1)) (by
        filter_upwards [chain 0 (Nat.succ_pos _)] with k hk
        simpa [eval_comp] using hk)
    have hs := volume_diff_step r (p 0) (p 1) (by simpa using bound 0 (by omega)) h
    have tail := ih (fun i => p (i+1))
      (fun i hi => by simpa using bound (i+1) (by omega))
      (fun i hi => chain (i+1) (by omega)) last
    change (r.factorial : ℝ) * (p 1).coeff r = value at tail
    rw [hs] at tail
    rw [← tail, Nat.factorial_succ]
    push_cast
    ring

#print axioms volume_diff_intersection
end Q473Plus.Cad
