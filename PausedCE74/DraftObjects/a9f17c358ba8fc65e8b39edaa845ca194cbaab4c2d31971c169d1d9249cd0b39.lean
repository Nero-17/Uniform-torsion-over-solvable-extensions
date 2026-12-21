import Q473VolumeActualGenericLength
import Q473VolumeFactorialLoss

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_actual_factorial_loss {J P : Type} [Fintype J] [Group P]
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
    let rank := fun n i => (Finset.univ.filter (fun d : D n =>
      ((E n i).symm d).1 ∈ discMarked (ρ i) (eps i) (e n i))).card
    let p := fun n i => Polynomial.C (rank n i : ℝ) * boundary i + error n i
    (∀ n i, rank n i = ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y) ∧
    (∀ n i, Fintype.card (D n) = ∑ y, e n i y * deg n i y) ∧
    (∀ n, (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) =
      (r + 1 : ℝ) * ∑ i, intersection i * rank n i) ∧
    Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) /
      Fintype.card (D n)) atTop (𝓝 0) := by
  intro rank p
  have h := volume_actual_generic_length (C := C) ρ eps pos σ null e deg E step
  exact ⟨h.1, h.2.2, volume_boundary_factorial_loss r boundary intersection lead
    rank error small (fun n => Fintype.card (D n)) h.2.1⟩

end Q473Plus.Cad
