import Q473VolumeConstructedBoundary
open Filter Topology
namespace Q473Plus.Cad

/-- CE74 2576–2610. The boundary dimension is r, the ambient dimension r+1. -/
theorem volume_boundary_factorial_loss {J : Type} [Fintype J]
    (r : ℕ) (boundary : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (rank : ℕ → J → ℕ) (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d : ℕ → ℕ)
    (mass : ∀ i, Tendsto (fun n => (rank n i : ℝ) / d n) atTop (𝓝 0)) :
    let p := fun n i => Polynomial.C (rank n i : ℝ) * boundary i + error n i
    (∀ n, (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) =
      (r + 1 : ℝ) * ∑ i, intersection i * rank n i) ∧
    Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) / d n)
      atTop (𝓝 0) := by
  intro p
  have exactLoss (n : ℕ) : (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) =
      (r + 1 : ℝ) * ∑ i, intersection i * rank n i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((r+1).factorial : ℝ) * (Polynomial.C (rank n i : ℝ) * boundary i + error n i).coeff r = (r + 1 : ℝ) * (intersection i * rank n i)
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_degree_lt (small n i), ← lead i, Nat.factorial_succ]
    push_cast
    ring
  refine ⟨exactLoss, ?_⟩
  have h : Tendsto (fun n => ∑ i, intersection i * ((rank n i : ℝ) / d n))
      atTop (𝓝 (∑ i, intersection i * (0 : ℝ))) :=
    tendsto_finsetSum _ fun i _ => (mass i).const_mul (intersection i)
  simp only [mul_zero, Finset.sum_const_zero] at h
  simp only [exactLoss, mul_div_assoc, Finset.sum_div]
  simpa only [mul_zero] using h.const_mul (r + 1 : ℝ)

#print axioms volume_boundary_factorial_loss
end Q473Plus.Cad

