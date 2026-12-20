import Q473VolumeTotalLocalLoss
open Filter Module
namespace Q473Plus.Cad

theorem volume_kernel_lower_on_peak
    (A R P : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ n k, AddCommGroup (P n k)] [∀ n k, Module ℂ (P n k)]
    [∀ n k, FiniteDimensional ℂ (P n k)]
    (f : ∀ n k, A n k →ₗ[ℂ] R n k)
    (extension : ∀ n k, LinearMap.ker (f n k) →ₗ[ℂ] P n k)
    (inj : ∀ n k, Function.Injective (extension n k))
    (r : ℕ) (m d : ℕ → ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (c : ℝ)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A n (φ k)) / d n)
    (loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
        finrank ℂ (LinearMap.range (f n k)) / d n < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (P n (φ k)) / d n := by
  intro ε hε
  filter_upwards [loss (ε / 2) (half_pos hε)] with n hn
  filter_upwards [peak n (ε / 2) (half_pos hε), hφ.eventually hn] with k hp hl
  have hr : (finrank ℂ (A n (φ k)) : ℝ) ≤
      (finrank ℂ (LinearMap.range (f n (φ k))) : ℝ) + finrank ℂ (P n (φ k)) := by
    exact_mod_cast (show finrank ℂ (A n (φ k)) ≤
        finrank ℂ (LinearMap.range (f n (φ k))) + finrank ℂ (P n (φ k)) from
      (f n (φ k)).finrank_range_add_finrank_ker.symm.le.trans
        (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective
          (extension n (φ k)) (inj n (φ k))) _))
  have hw := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ ((r+1).factorial : ℝ) /
      (m (φ k) : ℝ)^(r+1) by positivity)) (show (0 : ℝ) ≤ d n by positivity)
  rw [mul_add, add_div] at hw
  change ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
    finrank ℂ (LinearMap.range (f n (φ k))) / d n < ε / 2 at hl
  linarith only [hp, hl, hw]

#print axioms volume_kernel_lower_on_peak
end Q473Plus.Cad
