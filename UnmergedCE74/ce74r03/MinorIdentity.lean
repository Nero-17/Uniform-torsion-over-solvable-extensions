import Mathlib

namespace Q473Plus.Lie.Grid

variable {R ι τ : Type*} [CommRing R] [Fintype ι] [Fintype τ]

/-- The three bracket rows use respectively (e,f,H), (H,e,2e), (H,f,-2f). -/
theorem minorIdentity_bracket (p : R) (s : ℕ)
    (C : ι → ι → R) (u v : ι → R) (w : R) :
    (∑ i, ∑ j, C i j * (p^s * u i) * (p^s * v j)) - p^s * (p^s * w) =
      p^(2*s) * ((∑ i, ∑ j, C i j * u i * v j) - w) := by
  rw [mul_sub, two_mul, pow_add, ← mul_assoc (p^s) (p^s) w]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem minorIdentity_inverse (p : R) (s : ℕ) (l u : ι → R) (z : R) :
    (∑ i, l i * (p^s * u i)) * (p^s * z) - p^(2*s) =
      p^(2*s) * ((∑ i, l i * u i) * z - 1) := by
  have h : (∑ i, l i * (p^s * u i)) = p^s * ∑ i, l i * u i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, two_mul, pow_add]
  ring

/-- Constant plus linear blocks of the two differentials, evaluated
with the same witness scaling as the splitting operators. -/
theorem minorIdentity_split (p : R) (s : ℕ)
    (D₀ D₁ P : τ → R) (Q E₀ E₁ : ι → R) (δ : R) :
    (∑ j, (p^s * D₀ j + p^s * D₁ j) * (p^s * P j)) +
      (∑ i, (p^s * Q i) * (p^s * E₀ i + p^s * E₁ i)) - p^(2*s) * δ =
    p^(2*s) * ((∑ j, (D₀ j + D₁ j) * P j) +
      (∑ i, Q i * (E₀ i + E₁ i)) - δ) := by
  rw [mul_sub, mul_add (p^(2*s)), two_mul, pow_add]
  simp only [Finset.mul_sum]
  refine congrArg (fun a => a - p^s * p^s * δ) (congrArg₂ (· + ·) ?_ ?_)
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

end Q473Plus.Lie.Grid

