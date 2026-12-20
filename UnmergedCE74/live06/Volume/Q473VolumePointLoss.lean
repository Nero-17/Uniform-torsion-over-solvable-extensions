import Q473VolumeFactorialLoss
open Filter Topology Module
namespace Q473Plus.Cad

theorem volume_point_boundary_lead {K : Type*} [Field K]
    {C : Type*} [Fintype C] (L : C → Type*) [∀ c, Field (L c)]
    [∀ c, Algebra K (L c)] [∀ c, FiniteDimensional K (L c)]
    (length : C → ℕ) {S : Type*} [AddCommGroup S] [Module K S]
    (sections : S ≃ₗ[K] (∀ c, Fin (length c) → L c))
    (p : Polynomial ℝ) (deg : p.natDegree = 0) (m : ℝ)
    (sample : p.eval m = (finrank K S : ℝ)) :
    ((0 : ℕ).factorial : ℝ) * p.coeff 0 =
      ((∑ c, length c * finrank K (L c) : ℕ) : ℝ) := by
  classical
  have h : finrank K S = ∑ c, length c * finrank K (L c) := by
    rw [sections.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Module.finrank_pi_fintype]
    simp
  have constant := Polynomial.eq_C_of_natDegree_eq_zero deg
  have value := congrArg (fun q : Polynomial ℝ => q.eval m) constant
  simp only [Polynomial.eval_C, sample, h] at value
  simpa using value.symm

theorem volume_point_boundary_loss {J : Type} [Fintype J]
    (boundary : J → Polynomial ℝ) (length : J → ℕ)
    (lead : ∀ i, ((0 : ℕ).factorial : ℝ) * (boundary i).coeff 0 = (length i : ℝ))
    (rank : ℕ → J → ℕ) (d : ℕ → ℕ)
    (mass : ∀ i, Tendsto (fun n => (rank n i : ℝ) / d n) atTop (𝓝 0)) :
    (∀ n, (∑ i, (Polynomial.C (rank n i : ℝ) * boundary i).coeff 0) =
      ∑ i, (length i : ℝ) * rank n i) ∧
    Tendsto (fun n => (∑ i, (Polynomial.C (rank n i : ℝ) * boundary i).coeff 0) /
      d n) atTop (𝓝 0) := by
  have h := volume_boundary_factorial_loss 0 boundary (fun i => (length i : ℝ))
    lead rank (fun _ _ => 0) (by intros; simp) d mass
  simpa using h

theorem volume_empty_boundary_loss {J : Type} [Fintype J] [IsEmpty J]
    (cost : ℕ → J → ℝ) (d : ℕ → ℕ) :
    Tendsto (fun n => (∑ i, cost n i) / d n) atTop (𝓝 0) := by
  simp

#print axioms volume_point_boundary_lead
#print axioms volume_point_boundary_loss
end Q473Plus.Cad
