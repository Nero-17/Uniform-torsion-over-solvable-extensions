import Q473VolumeActualGenericLength
import Q473VolumeCohomologyLoss
open Module

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_actual_cohomology_loss {J P : Type} [Fintype J] [Group P]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, 0 < k → ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩) 
    (r : ℕ)
    (S H : J → ℕ → ℕ → Type)
    [∀ a i k, AddCommGroup (S a i k)] [∀ a i k, Module ℂ (S a i k)]
    [∀ a i k, FiniteDimensional ℂ (S a i k)]
    [∀ a i k, AddCommGroup (H a i k)] [∀ a i k, Module ℂ (H a i k)]
    (seq : ∀ a i, i < r → ∀ᶠ k in atTop,
      ∃ (mul : S a i k →ₗ[ℂ] S a i (k+1))
        (res : S a i (k+1) →ₗ[ℂ] S a (i+1) (k+1))
        (δ : S a (i+1) (k+1) →ₗ[ℂ] H a i k),
        Function.Injective mul ∧ LinearMap.range mul = LinearMap.ker res ∧
          LinearMap.range res = LinearMap.ker δ)
    (vanish : ∀ a i, i < r → ∀ᶠ k in atTop, Subsingleton (H a i k))
    (p : J → ℕ → Polynomial ℝ)
    (hilb : ∀ a i, i ≤ r → ∀ᶠ k in atTop,
      (finrank ℂ (S a i k) : ℝ) = (p a i).eval (k : ℝ))
    (bound : ∀ a i, i ≤ r → (p a i).natDegree ≤ r - i)
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ)) :
    let rank := fun n i => (Finset.univ.filter (fun d : D n =>
      ((E n i).symm d).1 ∈ discMarked (ρ i) (eps i) (e n i))).card
    let q := fun n i => Polynomial.C (rank n i : ℝ) * p i 0 + error n i
    (∀ n i, rank n i = ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y) ∧
    (∀ n i, Fintype.card (D n) = ∑ y, e n i y * deg n i y) ∧
    (∀ᶠ k : ℕ in atTop,
      (∀ n, (∑ i, ((r+1).factorial : ℝ) * (q n i).coeff r) =
        (r + 1 : ℝ) * ∑ i, (finrank ℂ (S i r k) : ℝ) * rank n i) ∧
      Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (q n i).coeff r) /
        Fintype.card (D n)) atTop (𝓝 0)) := by
  intro rank q
  have allPowers : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
    intro i k hk
    exact null i k (Nat.pos_of_ne_zero (fun h => hk (by rw [h, pow_zero]))) hk
  have h := volume_actual_generic_length (C := C) ρ eps pos σ allPowers e deg E step
  exact ⟨h.1, h.2.2, volume_cohomology_factorial_loss r S H seq vanish p hilb bound
    rank error small (fun n => Fintype.card (D n)) h.2.1⟩

#print axioms volume_actual_cohomology_loss
end Q473Plus.Cad
