import Q473VolumeFactorialLoss
open Filter Topology
namespace Q473Plus.Cad
theorem volume_center_subsequence_loss {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0)) :
    Tendsto (fun k => (∑ i, ((r+1).factorial : ℝ) *
      (Polynomial.C ((Finset.univ.filter (marked (φ k) i)).card : ℝ) * q i +
        error (φ k) i).coeff r) / d (φ k)) atTop (𝓝 0) := by
  have h := volume_boundary_factorial_loss r q intersection lead
    (fun n i => (Finset.univ.filter (marked n i)).card) error small d mass
  exact h.2.comp hφ
end Q473Plus.Cad
