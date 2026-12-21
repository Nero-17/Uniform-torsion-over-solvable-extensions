import Q473VolumeJointRetainedCofinalGrowth
import Q473Plus.Volume.AtlasCost
open Q473Plus.Volume Q473Plus.Volume.Cartier
open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_joint_retained_regular_growth {J : Type} [Fintype J]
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
        finrank ℂ (A (φ n) (ψ k)) / d (φ n))
    {I : Type} (Y : ℕ → ∀ j, Resolution I j)
    [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular]
    (embed : ∀ n k, LinearMap.ker (res n k) →ₗ[ℂ] (Y n (m k)).regular)
    (hinj : ∀ n k, Function.Injective (embed n k)) :
    ∀ᶠ n in atTop, 0 < φ n ∧ ∃ a : ℝ, 0 < a ∧ ∀ K N : ℕ, ∃ k ≥ K,
      N < m (ψ k) ∧ c / 2 <
        ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
          finrank ℂ (Y (φ n) (m (ψ k))).regular / d (φ n) ∧
      a * (m (ψ k) : ℝ)^(r+1) <
        (finrank ℂ (Y (φ n) (m (ψ k))).regular : ℝ) := by
  have growth := volume_joint_retained_cofinal_growth r q intersection lead marked error small
    d φ hφ mass hd m ψ hm hψ res upper hc peak
  filter_upwards [growth] with n hn
  obtain ⟨hn0, a, ha, hg⟩ := hn
  refine ⟨hn0, a, ha, ?_⟩
  intro K N
  obtain ⟨k, hk, hN, hp, hgk⟩ := hg K N
  have hdim := LinearMap.finrank_le_finrank_of_injective (embed (φ n) (ψ k)) (hinj (φ n) (ψ k))
  have hdim' : (finrank ℂ (LinearMap.ker (res (φ n) (ψ k))) : ℝ) ≤
      (finrank ℂ (Y (φ n) (m (ψ k))).regular : ℝ) := by exact_mod_cast hdim
  refine ⟨k, hk, hN, ?_, hgk.trans_le hdim'⟩
  exact hp.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdim' (by positivity)) (by positivity))
end Q473Plus.Cad

