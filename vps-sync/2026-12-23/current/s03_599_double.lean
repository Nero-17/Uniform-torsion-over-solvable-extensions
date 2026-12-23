import Mathlib

namespace Q473.CE74.Double599

variable {K : Type*} [Field K]

def col (B : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
    Matrix (Fin 2) (Fin 2) K :=
  !![B 0 j, B 1 j; B 2 j, -(B 0 j)]

def bracket (X Y : Matrix (Fin 2) (Fin 2) K) := X * Y - Y * X

set_option maxHeartbeats 1600000 in
theorem cyclic_twice [CharZero K] (B : Matrix (Fin 3) (Fin 3) K)
    (hB : B.det ≠ 0) :
    let X := col B 0
    let Y := col B 1
    let Z := col B 2
    let k := (-4 : K) * B.det
    k ≠ 0 ∧
    bracket (bracket Z X) (bracket X Y) = k • X ∧
    bracket (bracket X Y) (bracket Y Z) = k • Y ∧
    bracket (bracket Y Z) (bracket Z X) = k • Z := by
  dsimp only
  refine ⟨mul_ne_zero (by norm_num) hB, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bracket, col, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_three] <;>
      ring

end Q473.CE74.Double599
