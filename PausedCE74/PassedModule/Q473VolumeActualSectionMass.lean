import Q473VolumeActualCohomologyLoss
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_actual_section_mass {J P : Type} [Fintype J] [Group P]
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
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (B : ℕ → J → ℕ → Type) [∀ n i k, AddCommGroup (B n i k)]
    [∀ n i k, Module ℂ (B n i k)] [∀ n i k, FiniteDimensional ℂ (B n i k)]
    (Q : ℕ → J → Polynomial ℝ)
    (sectionHilbert : ∀ n i, ∀ᶠ k : ℕ in atTop,
      (finrank ℂ (B n i k) : ℝ) = (Q n i).eval (k : ℝ))
    (sectionMass : ∀ n i, ∀ᶠ k : ℕ in atTop,
      (finrank ℂ (B n i k) : ℝ) =
        ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ) *
        (finrank ℂ (S i 0 k) : ℝ) + (error n i).eval (k : ℝ)) :
    ∀ᶠ k : ℕ in atTop,
      (∀ n, (∑ i, ((r+1).factorial : ℝ) * (Q n i).coeff r) =
        (r + 1 : ℝ) * ∑ i, (finrank ℂ (S i r k) : ℝ) *
          ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ)) ∧
      Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (Q n i).coeff r) /
        Fintype.card (D n)) atTop (𝓝 0) := by
  have h := volume_actual_cohomology_loss (C := C) ρ eps pos σ null e deg E step
    r S H seq vanish p hilb bound error small
  let rank := fun n i => (Finset.univ.filter (fun d : D n =>
    ((E n i).symm d).1 ∈ discMarked (ρ i) (eps i) (e n i))).card
  have eq : ∀ n i, Q n i = Polynomial.C (rank n i : ℝ) * p i 0 + error n i := by
    intro n i
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_not_bddAbove
    rintro ⟨z, hz⟩
    obtain ⟨N, hN⟩ := exists_nat_gt z
    obtain ⟨k, hk, hb, hm, hs⟩ := ((eventually_ge_atTop N).and
      ((sectionHilbert n i).and ((sectionMass n i).and (hilb i 0 (Nat.zero_le r))))).exists
    apply (hN.trans_le (show (N : ℝ) ≤ k by exact_mod_cast hk)).not_ge
    apply hz
    change Polynomial.eval (k : ℝ) _ = Polynomial.eval (k : ℝ) _
    have hr : rank n i = _ := h.1 n i
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ← hb, hm, hs, hr]
  filter_upwards [h.2.2] with k hk
  simp only [eq, rank, h.1]
  simpa only [h.1] using hk

#print axioms volume_actual_section_mass
end Q473Plus.Cad
