import Q473VolumeCenterSubsequenceLoss
open Filter Topology
namespace Q473Plus.Cad
theorem volume_center_actual_tail {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    (hd : ∀ n, 0 < d n)
    (m ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    (rank : ℕ → ℕ → ℕ)
    (upper : ∀ n, ∀ t : ℝ, (∑ i, ((r+1).factorial : ℝ) *
      (Polynomial.C ((Finset.univ.filter (marked n i)).card : ℝ) * q i +
        error n i).coeff r) < t →
      ∀ᶠ k in atTop, ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * rank n k < t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        rank (φ n) (ψ k) / d (φ n) < ε := by
  intro ε hε
  have h := volume_center_subsequence_loss r q intersection lead marked error small d φ hφ mass
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  have pos : (0 : ℝ) < d (φ n) := by exact_mod_cast hd (φ n)
  have hu := upper (φ n) (ε * d (φ n)) ((div_lt_iff₀ pos).mp hn)
  filter_upwards [hψ.eventually hu] with k hk
  exact (div_lt_iff₀ pos).mpr hk

#print axioms volume_center_actual_tail
end Q473Plus.Cad
