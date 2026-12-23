import Mathlib

namespace Q473.Power2194

variable {M G : Type*} [AddCommGroup M] [Group G]

/-- Only the inverse identity on U and addition on a single logarithmic
line are used. Natural multiples stay in the domain of convergence. -/
theorem scaled_log (U : Subgroup G) (B : AddSubgroup M)
    (exp : M → G) (log : G → M)
    (small : ∀ u ∈ U, log u ∈ B)
    (inv : ∀ u ∈ U, exp (log u) = u)
    (line : ∀ x ∈ B, ∀ n m : ℕ,
      exp (n • x + m • x) = exp (n • x) * exp (m • x))
    (ℓ a c : ℕ) (u : G) (hu : u ∈ U) :
    exp ((ℓ ^ a) • ((ℓ ^ c) • log u)) = u ^ (ℓ ^ (a + c)) ∧
    exp ((ℓ ^ a) • ((ℓ ^ c) • log u)) ∈ U := by
  have add := line (log u) (small u hu)
  have zero : exp 0 = 1 := by
    have h := add 0 1
    simp only [zero_smul, zero_add, one_smul] at h
    exact mul_right_cancel (show exp 0 * exp (log u) = 1 * exp (log u) by
      rw [one_mul]; exact h.symm)
  have power (n : ℕ) : exp (n • log u) = u ^ n := by
    induction n with
    | zero => rw [zero_smul, zero, pow_zero]
    | succ n ih =>
      have h := add n 1
      rw [one_smul, ih, inv u hu] at h
      rw [succ_nsmul, h, pow_succ]
  rw [← mul_smul, ← pow_add, power]
  exact ⟨rfl, U.pow_mem hu _⟩

theorem matrix_scaled_log {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (U : Subgroup (Matrix ι ι R)ˣ) (B : AddSubgroup (Matrix ι ι R))
    (exp : Matrix ι ι R → (Matrix ι ι R)ˣ) (log : (Matrix ι ι R)ˣ → Matrix ι ι R)
    (small : ∀ u ∈ U, log u ∈ B)
    (inv : ∀ u ∈ U, exp (log u) = u)
    (add : ∀ x ∈ B, ∀ y ∈ B, Commute x y → exp (x + y) = exp x * exp y)
    (ℓ a c : ℕ) (u : (Matrix ι ι R)ˣ) (hu : u ∈ U) :
    exp ((ℓ ^ a) • ((ℓ ^ c) • log u)) = u ^ (ℓ ^ (a + c)) ∧
    exp ((ℓ ^ a) • ((ℓ ^ c) • log u)) ∈ U := by
  refine scaled_log U B exp log small inv ?_ ℓ a c u hu
  intro x hx n m
  apply add _ (B.nsmul_mem hx n) _ (B.nsmul_mem hx m)
  change (n • x) * (m • x) = (m • x) * (n • x)
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  exact smul_comm n m (x * x)

end Q473.Power2194
