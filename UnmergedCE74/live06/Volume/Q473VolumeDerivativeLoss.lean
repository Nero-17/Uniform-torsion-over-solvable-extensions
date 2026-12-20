import Q473VolumeFactorialLoss
open Filter Topology
namespace Q473Plus.Cad

theorem volume_derivative_intersection (p : Polynomial ℝ) (r : ℕ) :
    ((Polynomial.derivative^[r]) p).coeff 0 = (r.factorial : ℝ) * p.coeff r := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Polynomial.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

theorem volume_derivative_loss {J : Type} [Fintype J]
    (r : ℕ) (boundary : J → Polynomial ℝ)
    (rank : ℕ → J → ℕ) (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    :
    ∀ n, (∑ i, ((r+1).factorial : ℝ) *
      (Polynomial.C (rank n i : ℝ) * boundary i + error n i).coeff r) =
      (r + 1 : ℝ) * ∑ i, ((Polynomial.derivative^[r]) (boundary i)).coeff 0 * rank n i :=
by
  intro n
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_eq_zero_of_degree_lt (small n i),
    volume_derivative_intersection, Nat.factorial_succ]
  push_cast
  ring

#print axioms volume_derivative_loss
end Q473Plus.Cad

