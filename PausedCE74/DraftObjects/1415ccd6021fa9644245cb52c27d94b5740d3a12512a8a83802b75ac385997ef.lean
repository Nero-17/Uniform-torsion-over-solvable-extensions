import Q473VolumeJointRetainedTail
open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_joint_retained_cofinal_growth {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (m ψ : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hψ : Tendsto ψ atTop atTop)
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
    (peak : ∀ᶠ n in atTop, ∀ᶠ k in atTop, c ≤
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A (φ n) (ψ k)) / d (φ n)) :
    ∀ᶠ n in atTop, 0 < φ n ∧ ∃ a : ℝ, 0 < a ∧ ∀ K N : ℕ, ∃ k ≥ K,
      N < m (ψ k) ∧ c / 2 <
        ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
          finrank ℂ (LinearMap.ker (res (φ n) (ψ k))) / d (φ n) ∧
      a * (m (ψ k) : ℝ)^(r+1) <
        (finrank ℂ (LinearMap.ker (res (φ n) (ψ k))) : ℝ) := by
  have tail := volume_joint_retained_tail r q intersection lead marked error small
    d φ hφ mass hd m ψ hψ res upper hc peak
  filter_upwards [tail, hφ.eventually (eventually_ge_atTop 1)] with n hn hn1
  change 1 ≤ φ n at hn1
  have hd' : (0 : ℝ) < d (φ n) := by exact_mod_cast hd (φ n)
  have hf : (0 : ℝ) < ((r+1).factorial : ℝ) := by positivity
  refine ⟨hn1, (c/2) * d (φ n) / ((r+1).factorial : ℝ), by positivity, ?_⟩
  intro K N
  obtain ⟨k, hk, hK, hN⟩ := (hn.and ((eventually_ge_atTop K).and
    ((hm.comp hψ).eventually (eventually_ge_atTop (N+1))))).exists
  change N + 1 ≤ m (ψ k) at hN
  have hj : 0 < m (ψ k) := by omega
  refine ⟨k, hK, hN, hk, ?_⟩
  have h := (lt_div_iff₀ hd').mp hk
  have hj' : 0 < (m (ψ k) : ℝ)^(r+1) := by positivity
  rw [div_mul_eq_mul_div ((r+1).factorial : ℝ)] at h
  have hh := (lt_div_iff₀ hj').mp h
  rw [div_mul_eq_mul_div ((c / 2) * (d (φ n) : ℝ)), div_lt_iff₀ hf]
  exact hh.trans_eq (mul_comm _ _)
end Q473Plus.Cad
