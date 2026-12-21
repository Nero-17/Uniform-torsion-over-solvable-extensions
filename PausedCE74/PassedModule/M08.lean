import L08
import Q473Plus.Lie.TripleLift

namespace Q473Plus.Lie.Triple

private def powerBall (X : Type*) [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) (k : ℤ) : AddSubgroup X where
  carrier := {z | ‖z‖ ≤ r ^ k}
  zero_mem' := by change ‖(0 : X)‖ ≤ r ^ k; rw [norm_zero]; positivity
  add_mem' := by
    intro a b ha hb
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  neg_mem' := by
    intro a ha
    change ‖-a‖ ≤ r ^ k
    rw [norm_neg]
    exact ha

theorem lift_iterate_norms {K V : Type*} [Field K]
    [NormedAddCommGroup V] [Module K V] [IsUltrametricDist V]
    [IsUltrametricDist (Coords V)]
    (b : V →ₗ[K] V →ₗ[K] V) (bound : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖)
    (jac : ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0)
    (skew : ∀ x y, b x y = -b y x) (alt : ∀ x, b x x = 0)
    (P : Coords V →+ Coords V) (Q : V →+ Coords V) (x : Coords V)
    {r : ℝ} (hr : 0 < r) (hlt : r < 1)
    (base : ‖residual b x‖ ≤ r^10)
    (hp : ∀ w, ‖P w‖ ≤ r⁻¹*‖w‖) (hQ : ∀ w, ‖Q w‖ ≤ r⁻¹*‖w‖)
    (initial : ∀ w, ‖differential b x (P w) + Q (boundary b x w) - w‖ ≤ r^4 * ‖w‖) :
    ∀ j : ℕ, let y := (fun z => z - P (residual b z))^[j] x;
      (‖y - x‖ ≤ r^9 ∧ ‖residual b y‖ ≤ r^(10 + 4*j)) ∧
        ‖P (residual b y)‖ ≤ r^(9 + 4*j) := by
  have anti : Antitone (powerBall (Coords V) hr) := by
    intro i j hij z hz
    change ‖z‖ ≤ r ^ j at hz
    change ‖z‖ ≤ r ^ i
    rw [show j = i + ((j-i).toNat : ℤ) by omega, zpow_add₀ hr.ne', zpow_natCast] at hz
    exact hz.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hlt.le))
  have loss (k : ℤ) (z : Coords V) (hz : ‖z‖ ≤ r ^ k) :
      ‖P z‖ ≤ r ^ (k - 1) := by
    rw [zpow_sub₀ hr.ne', zpow_one, div_eq_mul_inv, mul_comm]
    exact (hp z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have sq (k : ℤ) (v : Coords V) (hv : ‖v‖ ≤ r ^ k) :
      ‖quad b v‖ ≤ r ^ (2 * k) := by
    rw [two_mul, zpow_add₀ hr.ne']
    exact (quad_bound b bound v).trans (by
      rw [pow_two]
      exact mul_le_mul hv hv (norm_nonneg _) (by positivity))
  have split (k : ℤ) (z : Coords V) (hz : ‖z‖ ≤ r ^ k) :
      ‖differential b x (P z) + Q (boundary b x z) - z‖ ≤ r ^ (k + 4 * (1 : ℤ)) := by
    rw [zpow_add₀ hr.ne', mul_one, mul_comm (r ^ k), show r ^ (4 : ℤ) = r ^ (4 : ℕ) by norm_num]
    exact (initial z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have variation (y : Coords V) (hy : ‖y-x‖ ≤ r ^ (9 * (1 : ℤ)))
      (k : ℤ) (z : Coords V) (hz : ‖z‖ ≤ r ^ k) :
      ‖(differential b y (P z) + Q (boundary b y z)) -
        (differential b x (P z) + Q (boundary b x z))‖ ≤ r ^ (k + 8 * (1 : ℤ)) := by
    have hd : dist y x ≤ r ^ (9 : ℤ) := by
      rw [dist_eq_norm]
      simpa only [mul_one] using hy
    have e : r ^ (k + 8 * (1 : ℤ)) = r ^ (9 : ℤ) * r ^ (k - 1) := by
      rw [← zpow_add₀ hr.ne', show k + 8 * (1 : ℤ) = 9 + (k - 1) by omega]
    rw [add_sub_add_comm, ← map_sub, e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (diff_bound b bound x y (P z)).trans
        (mul_le_mul hd (loss k z hz) (norm_nonneg _) (by positivity))
    · refine (hQ _).trans ?_
      rw [zpow_sub₀ hr.ne', zpow_one, div_eq_mul_inv,
        show r ^ (9 : ℤ) * (r ^ k * r⁻¹) = r⁻¹ * (r ^ (9 : ℤ) * r ^ k) by ring]
      exact mul_le_mul_of_nonneg_left ((boundary_bound b bound x y z).trans
        (mul_le_mul hd hz (norm_nonneg _) (by positivity))) (by positivity)
  have start : residual b x ∈ powerBall (Coords V) hr (10 * 1) := by
    change ‖residual b x‖ ≤ r ^ ((10 : ℤ) * 1)
    simpa using base
  intro j
  have h := fixed_homotopy_iterate_bounds (residual b) (differential b) (boundary b)
    P Q (quad b) (powerBall (Coords V) hr) (powerBall (Coords V) hr) anti anti
    x 1 (by decide) start (expansion b) (bianchi b jac skew alt) loss sq split variation j
  have castPow (n : ℕ) : r ^ (n + 4 * j) =
      r ^ (((n : ℤ) + 4 * (j : ℤ)) * 1) := by
    rw [← zpow_natCast r (n + 4 * j)]
    push_cast
    rw [mul_one]
  rw [castPow 10, castPow 9, show r ^ (9 : ℕ) = r ^ (9 * (1 : ℤ)) by norm_num]
  exact h

end Q473Plus.Lie.Triple
