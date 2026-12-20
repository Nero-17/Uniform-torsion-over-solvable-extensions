import Q473VolumeHyperplaneDiff
open Filter Module
namespace Q473Plus.Cad

theorem hyperplane_chain_of_cohomology_vanishing (r : ℕ)
    (S H : ℕ → ℕ → Type) [∀ i k, AddCommGroup (S i k)]
    [∀ i k, Module ℂ (S i k)] [∀ i k, FiniteDimensional ℂ (S i k)]
    [∀ i k, AddCommGroup (H i k)] [∀ i k, Module ℂ (H i k)]
    (seq : ∀ i < r, ∀ᶠ k in atTop,
      ∃ (mul : S i k →ₗ[ℂ] S i (k+1)) (res : S i (k+1) →ₗ[ℂ] S (i+1) (k+1))
        (δ : S (i+1) (k+1) →ₗ[ℂ] H i k),
        Function.Injective mul ∧ LinearMap.range mul = LinearMap.ker res ∧
          LinearMap.range res = LinearMap.ker δ)
    (vanish : ∀ i < r, ∀ᶠ k in atTop, Subsingleton (H i k))
    (p : ℕ → Polynomial ℝ)
    (hilb : ∀ i ≤ r, ∀ᶠ k in atTop, (finrank ℂ (S i k) : ℝ) = (p i).eval (k : ℝ)) :
    ∀ i < r, ∀ᶠ k : ℕ in atTop, (p i).eval ((k : ℝ)+1) - (p i).eval (k : ℝ) =
      (p (i+1)).eval ((k : ℝ)+1) := by
  refine hyperplane_polynomial_chain r S ?_ p hilb
  intro i hi
  filter_upwards [seq i hi, vanish i hi] with k hex hv
  obtain ⟨mul, res, δ, inj, middle, last⟩ := hex
  refine ⟨mul, res, inj, middle, ?_⟩
  intro x
  have hx : x ∈ LinearMap.range res := by
    rw [last, LinearMap.mem_ker]
    exact hv.elim _ _
  exact hx

#print axioms hyperplane_chain_of_cohomology_vanishing
end Q473Plus.Cad
