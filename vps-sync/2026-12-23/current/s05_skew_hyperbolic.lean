import Mathlib

namespace Q473.SkewHyperbolic
open Matrix
open scoped Matrix

abbrev Two (E : Type*) := Matrix (Fin 2) (Fin 2) E

variable {E : Type*} [Ring E] [StarRing E]

def Z (z : E) : Two E := !![0, z; -star z, 0]

theorem skew (z : E) : (Z z)ᴴ = -Z z := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Z, Matrix.conjTranspose_apply]

def H (z : E) : Two (Two E) := !![1, 0; Z z, 1]

def J (E : Type*) [Ring E] : Two (Two E) := !![0, 1; 1, 0]

theorem preserves (z : E) : (H z)ᴴ * J E * H z = J E := by
  have hz : star (Z z) = -Z z := skew z
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [H, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hz, skew]

end Q473.SkewHyperbolic
