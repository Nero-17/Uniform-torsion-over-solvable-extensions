import Mathlib

namespace Q473.Smith599

/-- Scaling preserves both change-of-basis units, including in dimension zero. -/
theorem scale_same_units {p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ_[p])
    (U V : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ)
    (e : Fin n → ℕ) (ordered : Monotone e)
    (smith : U.val * A * V.val = Matrix.diagonal (fun i => (p : ℤ_[p]) ^ e i))
    (m : ℕ) :
    U.val * ((p : ℤ_[p]) ^ m • A) * V.val =
      Matrix.diagonal (fun i => (p : ℤ_[p]) ^ (e i + m)) ∧
    Monotone (fun i => e i + m) := by
  refine ⟨?_, fun _ _ hij => Nat.add_le_add_right (ordered hij) m⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, smith]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.smul_apply, smul_eq_mul, pow_add, mul_comm]
  · simp [Matrix.smul_apply, Matrix.diagonal_apply, h]

end Q473.Smith599
