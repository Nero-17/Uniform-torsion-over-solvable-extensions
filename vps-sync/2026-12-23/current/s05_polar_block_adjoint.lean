import Mathlib

namespace Q473.PolarBlock
open Matrix
open scoped Matrix
variable {R I n : Type*} [Ring R] [StarRing R] [Fintype n] [DecidableEq n]
  (ρ : R →+* Matrix n n ℚ) (M : Matrix n n ℚ)

def L (X : Matrix I I R) : Matrix (I × n) (I × n) ℚ :=
  Matrix.of fun a b => ρ (X a.1 b.1) a.2 b.2

def P (I : Type*) [DecidableEq I] : Matrix (I × n) (I × n) ℚ :=
  Matrix.of fun a b => if a.1 = b.1 then M a.2 b.2 else 0

variable [Fintype I]

theorem L_mul (X Y : Matrix I I R) :
    L ρ (X * Y) = L ρ X * L ρ Y := by
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp only [L, Matrix.of_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply,
    map_mul, Fintype.sum_prod_type]

variable [DecidableEq I]
  (adj : ∀ x : R, M * ρ (star x) = (ρ x)ᵀ * M)
include adj

theorem block_adjoint (X : Matrix I I R) :
    P M I * L ρ Xᴴ = (L ρ X)ᵀ * P M I := by
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  have h := congrArg (fun B : Matrix n n ℚ => B u v) (adj (X j i))
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, L, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simpa [ite_mul, mul_ite] using h

theorem block_gram (X : Matrix I I R) :
    P M I * L ρ (Xᴴ * X) = (L ρ X)ᵀ * P M I * L ρ X := by
  rw [L_mul, ← Matrix.mul_assoc, block_adjoint ρ M adj]

end Q473.PolarBlock
#print axioms Q473.PolarBlock.block_gram
