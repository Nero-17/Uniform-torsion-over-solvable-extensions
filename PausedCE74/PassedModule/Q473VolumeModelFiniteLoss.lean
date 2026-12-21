import Q473VolumeEnvelopeAllMultiples
open Filter Topology
namespace Q473Plus.Cad
theorem volume_model_finite_loss {J : Type} [Fintype J]
    (d : ℕ → ℕ) (r : ℝ) (I : J → ℝ) (ρ : ℕ → J → ℝ)
    (mass : ∀ i, Tendsto (fun n => ρ n i / (d n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => r * (∑ i, I i * ρ n i) / (d n : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ i, I i * (ρ n i / (d n : ℝ))) atTop
      (𝓝 (∑ i, I i * (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    exact (mass i).const_mul (I i)
  have eq : (fun n => r * (∑ i, I i * ρ n i) / (d n : ℝ)) =
      (fun n => r * (∑ i, I i * (ρ n i / (d n : ℝ)))) := by
    funext n
    rw [mul_div_assoc, Finset.sum_div]
    simp only [mul_div_assoc]
  rw [eq]
  simpa using hs.const_mul r
#print axioms volume_model_finite_loss
end Q473Plus.Cad
