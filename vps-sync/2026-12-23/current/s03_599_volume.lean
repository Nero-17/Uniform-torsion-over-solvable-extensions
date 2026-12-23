import Mathlib

namespace Q473.Volume599

variable {K : Type*} [Field K]

def columnMatrix (B : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) :
    Matrix (Fin 2) (Fin 2) K :=
  !![B 0 i, B 1 i; B 2 i, -(B 0 i)]

def bracket (X Y : Matrix (Fin 2) (Fin 2) K) := X * Y - Y * X

def cyclic (B : Matrix (Fin 3) (Fin 3) K) :
    Fin 3 → Matrix (Fin 2) (Fin 2) K :=
  ![bracket (columnMatrix B 1) (columnMatrix B 2),
    bracket (columnMatrix B 2) (columnMatrix B 0),
    bracket (columnMatrix B 0) (columnMatrix B 1)]

def tracePairing (B : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => Matrix.trace (cyclic B i * columnMatrix B j)

theorem cyclic_trace (B : Matrix (Fin 3) (Fin 3) K) :
    tracePairing B = (2 * B.det) • (1 : Matrix (Fin 3) (Fin 3) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tracePairing, cyclic, bracket, columnMatrix, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.det_fin_three] <;>
    ring

theorem basis_volume [CharZero K] (B : Matrix (Fin 3) (Fin 3) K)
    (hB : B.det ≠ 0) :
    2 * B.det ≠ 0 ∧
    tracePairing B = (2 * B.det) • (1 : Matrix (Fin 3) (Fin 3) K) :=
  ⟨mul_ne_zero (by norm_num) hB, cyclic_trace B⟩

end Q473.Volume599
