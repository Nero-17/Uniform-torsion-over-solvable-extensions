import Mathlib

noncomputable section
namespace Q473.TraceCoordinates

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

def D (c : ι → ι → ι → ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ∑ k, ∑ l, c j k l * c i l k

def gram (b : Module.Basis ι ℚ A) : Matrix ι ι ℚ :=
  Matrix.of fun i j => LinearMap.trace ℚ A (Algebra.lmul ℚ A (b i * b j))

variable (b : Module.Basis ι ℚ A) (c : ι → ι → ι → ℤ)
  (hc : ∀ i j k, (c i j k : ℚ) = b.repr (b i * b j) k)

include hc in
theorem cast_D : (D c).map (Int.castRingHom ℚ) = gram b := by
  ext i j
  change ((∑ k, ∑ l, c j k l * c i l k : ℤ) : ℚ) =
    LinearMap.trace ℚ A (Algebra.lmul ℚ A (b i * b j))
  rw [map_mul, LinearMap.trace_eq_matrix_trace ℚ b]
  change _ = Matrix.trace (LinearMap.toMatrix b b
    ((Algebra.lmul ℚ A (b i)).comp (Algebra.lmul ℚ A (b j))))
  rw [LinearMap.toMatrix_comp b b b]
  simp only [Int.cast_sum, Int.cast_mul, hc, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

include hc in
theorem det_ne_zero : (D c).det ≠ 0 ↔ (gram b).det ≠ 0 := by
  have hd : ((D c).det : ℚ) = ((D c).map (Int.castRingHom ℚ)).det :=
    (Int.castRingHom ℚ).map_det (D c)
  rw [← cast_D b c hc, ← hd]
  simp

end Q473.TraceCoordinates
