import Q473VolumeActualGenericLength
import Q473VolumeFactorialLoss

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem c08_actual_factorial_loss {J P : Type} [Group P] [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
    (r : ℕ) (boundary : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ)) :
    let rank := fun n i => ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y
    let p := fun n i => Polynomial.C (rank n i : ℝ) * boundary i + error n i
    Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) /
      Fintype.card (D n)) atTop (𝓝 0) := by
  intro rank p
  obtain ⟨eq, mass, _⟩ := volume_actual_generic_length ρ eps pos σ null e deg E step
  have loss : ∀ i, Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
    intro i
    apply (mass i).congr'
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp only [rank]
    simp only [eq n i]
  exact (volume_boundary_factorial_loss r boundary intersection lead rank error small
    (fun n => Fintype.card (D n)) loss).2

end Q473Plus.Cad
