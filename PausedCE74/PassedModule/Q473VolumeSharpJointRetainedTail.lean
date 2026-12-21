import Q473VolumeJointKernelUpper
import Q473VolumeCenterActualTail
open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_sharp_joint_retained_tail {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (m ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    {A B : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (B n k)] [∀ n k, Module ℂ (B n k)]
    (res : ∀ n k, A n k →ₗ[ℂ] B n k)
    (upper : ∀ n, ∀ t : ℝ, (∑ i, ((r+1).factorial : ℝ) *
      (Polynomial.C ((Finset.univ.filter (marked n i)).card : ℝ) * q i +
        error n i).coeff r) < t →
      ∀ᶠ k in atTop, ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
        finrank ℂ (LinearMap.range (res n k)) < t)
    {c : ℝ} (hc : 0 < c)
    (peak : ∀ᶠ n in atTop, ∀ᶠ k in atTop, 3 * c / 2 ≤
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A (φ n) (ψ k)) / d (φ n)) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, c <
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (LinearMap.ker (res (φ n) (ψ k))) / d (φ n) := by
  have loss := volume_center_actual_tail r q intersection lead marked error small d φ hφ
    mass hd m ψ hψ (fun n k => finrank ℂ (LinearMap.range (res n k)))
    upper (c / 2) (half_pos hc)
  filter_upwards [loss, peak] with n hn hp
  filter_upwards [hn, hp] with k hk hpk
  rw [← (res (φ n) (ψ k)).finrank_range_add_finrank_ker, Nat.cast_add,
    mul_add, add_div] at hpk
  linarith only [hk, hpk]
end Q473Plus.Cad
