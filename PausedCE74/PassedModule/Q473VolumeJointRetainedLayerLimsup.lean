import Q473VolumeJointRetainedCofinalGrowth
open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_joint_retained_layer_limsup {J : Type} [Fintype J]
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
    ∀ᶠ n in atTop, 0 < φ n ∧ ENNReal.ofReal (c/2) ≤
      limsup (fun k : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
          finrank ℂ (LinearMap.ker (res (φ n) k)) / d (φ n))) atTop := by
  have growth := volume_joint_retained_cofinal_growth r q intersection lead marked error
    small d φ hφ mass hd m ψ hm hψ res upper hc peak
  filter_upwards [growth] with n hn
  obtain ⟨hn0, a, ha, hg⟩ := hn
  refine ⟨hn0, ?_⟩
  apply le_sInf
  intro b hb
  change ∀ᶠ k in atTop, ENNReal.ofReal
    (((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (LinearMap.ker (res (φ n) k)) / d (φ n)) ≤ b at hb
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hψ.eventually hb)
  obtain ⟨k, hk, _, hpeak, _⟩ := hg K 0
  exact (ENNReal.ofReal_le_ofReal hpeak.le).trans (hK k hk)
end Q473Plus.Cad