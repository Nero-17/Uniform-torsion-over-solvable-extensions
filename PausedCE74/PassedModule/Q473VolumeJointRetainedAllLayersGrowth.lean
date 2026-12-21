import Q473VolumeJointRetainedRegularGrowth
open Q473Plus.Volume.Cartier
open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_joint_retained_all_layers_growth {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d : ℕ → ℕ)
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
        finrank ℂ (A n (ψ k)) / d n)
    {I : Type} (Y : ℕ → ∀ j, Resolution I j)
    [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular]
    (embed : ∀ n k, LinearMap.ker (res n k) →ₗ[ℂ] (Y n (m k)).regular)
    (hinj : ∀ n k, Function.Injective (embed n k)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, ∃ j > N,
      c / 2 < ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
        finrank ℂ (Y n j).regular / d n ∧
      a * (j : ℝ)^(r+1) < (finrank ℂ (Y n j).regular : ℝ) := by
  have growth := volume_joint_retained_regular_growth r q intersection lead marked error
    small d id tendsto_id mass hd m ψ hm hψ res upper hc peak Y embed hinj
  apply eventually_atTop.1
  filter_upwards [growth] with n hn
  obtain ⟨_, a, ha, hg⟩ := hn
  refine ⟨a, ha, ?_⟩
  intro N
  obtain ⟨k, _, hN, hp, h⟩ := hg 0 N
  exact ⟨m (ψ k), hN, hp, h⟩
end Q473Plus.Cad