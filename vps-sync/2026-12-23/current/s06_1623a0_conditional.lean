import Mathlib

namespace Q473.CE74.Rosati1623
open Matrix
open scoped Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- In orthonormal coordinates the regular trace length is Frobenius length. -/
theorem trace_length (M : Matrix ι ι ℝ) :
    Real.sqrt (trace (Mᵀ * M)) = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [pow_two]
  exact Finset.sum_comm

theorem submultiplicative {A : Type*} [Mul A]
    (L : A → Matrix ι ι ℝ) (dag : A → A)
    (reg : ∀ x y, L (x * y) = L x * L y)
    (adj : ∀ x, L (dag x) = (L x)ᵀ) (x y : A) :
    Real.sqrt (trace (L (dag (x * y) * (x * y)))) ≤
      Real.sqrt (trace (L (dag x * x))) * Real.sqrt (trace (L (dag y * y))) := by
  simp only [reg, adj, trace_length]
  exact Matrix.frobenius_norm_mul _ _

theorem involution_sign (D : Matrix κ κ ℝ) (hD : D * D = 1) :
    D.det = 1 ∨ D.det = -1 := by
  apply sq_eq_one_iff.mp
  rw [pow_two, ← Matrix.det_mul, hD, Matrix.det_one]

/-- Columns of D are the coordinates of the involution in the order basis.
B lists left multiplication matrices in orthonormal coordinates. -/
theorem gram_discriminant (B : κ → Matrix ι ι ℝ) (D : Matrix κ κ ℝ)
    (hD : D * D = 1)
    (adj : ∀ i, (B i)ᵀ = ∑ k, D k i • B k) :
    (Matrix.of fun i j => trace ((B i)ᵀ * B j)).det =
      |(Matrix.of fun i j => trace (B i * B j)).det| := by
  let G : Matrix κ κ ℝ := Matrix.of fun i j => trace ((B i)ᵀ * B j)
  let T : Matrix κ κ ℝ := Matrix.of fun i j => trace (B i * B j)
  let F : Matrix (ι × ι) κ ℝ := Matrix.of fun p i => B i p.2 p.1
  have hf : G = Fᴴ * F := by
    ext i j
    simp [G, F, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  have hg : 0 ≤ G.det := by
    rw [hf]
    exact (Matrix.posSemidef_conjTranspose_mul_self F).det_nonneg
  have ht : G = Dᵀ * T := by
    ext i j
    change trace ((B i)ᵀ * B j) = _
    rw [adj, Finset.sum_mul, Matrix.trace_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Matrix.of_apply,
      smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  change G.det = |T.det|
  rw [← abs_of_nonneg hg, ht, Matrix.det_mul, Matrix.det_transpose, abs_mul]
  rcases involution_sign D hD with h | h <;> simp [h]

end Q473.CE74.Rosati1623
