import Mathlib

namespace Q473.Gram1361A
open Matrix
variable {R : Type} [Ring R]
abbrev Block (R : Type) := Matrix (Fin 2) (Fin 2) R

def leftBlock (a c : R) : Block R := !![1, c; a, 1 + a*c]
def leftInv (a c : R) : Block R := !![1 + c*a, -c; -a, 1]
def shear (z : R) : Block R := !![1, 0; z, 1]
def diag (x y : R) : Block R := !![x, 0; 0, y]

theorem integral_inverses (a c z : R) :
    leftBlock a c * leftInv a c = 1 ∧ leftInv a c * leftBlock a c = 1 ∧
    shear z * shear (-z) = 1 ∧ shear (-z) * shear z = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [leftBlock, leftInv, shear, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;> noncomm_ring

/-- R can itself be the two-by-two matrix ring over the order.
The cleared diagonal factors are (1,p²) and (p²,1). -/
theorem cleared (a c z : R) (p : ℤ) :
    let F := leftBlock a c * shear z * diag 1 ((p : R)^2)
    let B := diag ((p : R)^2) 1 * shear (-z) * leftInv a c
    F * B = (p : Block R)^2 ∧ B * F = (p : Block R)^2 := by
  have hd : diag 1 ((p : R)^2) * diag ((p : R)^2) 1 = (p : Block R)^2 ∧
      diag ((p : R)^2) 1 * diag 1 ((p : R)^2) = (p : Block R)^2 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.intCast_apply, pow_two]
  obtain ⟨hl, hr, hs, ht⟩ := integral_inverses a c z
  dsimp only
  constructor
  · rw [← mul_assoc, ← mul_assoc, mul_assoc (leftBlock a c * shear z), hd.1,
      ← Int.cast_pow, (Int.cast_commute (p^2) (leftBlock a c * shear z)).eq.symm,
      mul_assoc, mul_assoc, mul_assoc (leftBlock a c), ← mul_assoc (shear z), hs, one_mul, hl, mul_one]
  · simp only [mul_assoc]
    rw [← mul_assoc (leftInv a c), hr, one_mul, ← mul_assoc (shear (-z)), ht,
      one_mul, hd.2]

end Q473.Gram1361A
