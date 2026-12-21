import Q473VolumeCohomologyChain
import Q473VolumeDiffIntersection
import Q473VolumeFactorialLoss

open Filter Topology Module
namespace Q473Plus.Cad

theorem volume_cohomology_factorial_loss {J : Type} [Fintype J] (r : ℕ)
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
    (rank : ℕ → J → ℕ) (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n a, (error n a).degree < (r : WithBot ℕ))
    (d : ℕ → ℕ)
    (mass : ∀ a, Tendsto (fun n => (rank n a : ℝ) / d n) atTop (𝓝 0)) :
    let q := fun n a => Polynomial.C (rank n a : ℝ) * p a 0 + error n a
    ∀ᶠ k : ℕ in atTop,
      (∀ n, (∑ a, ((r+1).factorial : ℝ) * (q n a).coeff r) =
        (r + 1 : ℝ) * ∑ a, (finrank ℂ (S a r k) : ℝ) * rank n a) ∧
      Tendsto (fun n => (∑ a, ((r+1).factorial : ℝ) * (q n a).coeff r) / d n)
        atTop (𝓝 0) := by
  intro q
  have last : ∀ᶠ k : ℕ in atTop, ∀ a,
      (finrank ℂ (S a r k) : ℝ) = (p a r).eval (k : ℝ) :=
    Filter.eventually_all.mpr (fun a => hilb a r le_rfl)
  filter_upwards [last] with k hk
  refine volume_boundary_factorial_loss r (fun a => p a 0)
    (fun a => (finrank ℂ (S a r k) : ℝ)) ?_ rank error small d mass
  intro a
  refine volume_diff_intersection r (p a) (bound a)
    (hyperplane_chain_of_cohomology_vanishing r (S a) (H a) (seq a)
      (vanish a) (p a) (hilb a)) _ ?_
  have hd : (p a r).natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa using bound a r le_rfl)
  apply Eventually.of_forall
  intro j
  rw [hk a, Polynomial.eq_C_of_natDegree_eq_zero hd]
  simp

#print axioms volume_cohomology_factorial_loss
end Q473Plus.Cad
