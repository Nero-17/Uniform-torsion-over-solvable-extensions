import Mathlib

namespace Q473.MultTrace1755

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
variable (M : Type*) [Fintype M] [DecidableEq M]

def repeatAction (A : Matrix I I K) : Matrix (I × M) (I × M) K :=
  Matrix.of fun x y => A x.1 y.1 * (if x.2 = y.2 then 1 else 0)

def matrixUnit (j i : I) : Matrix I I K :=
  Matrix.of fun x y => if x = j then (if y = i then 1 else 0) else 0

theorem trace_product (A : Matrix I I K) (i j : I) :
    (repeatAction M A * repeatAction M (matrixUnit (K := K) j i)).trace =
      (Fintype.card M : K) * A i j := by
  have diag (x : I) (m : M) :
      (repeatAction M A * repeatAction M (matrixUnit (K := K) j i) : Matrix (I × M) (I × M) K) (x,m) (x,m) =
        if x = i then A x j else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single m]
      · by_cases h : x = i <;> simp [repeatAction, matrixUnit, h]
      · intro b _ hb
        simp [repeatAction, hb, Ne.symm hb]
      · simp
    · intro y _ hy
      simp [repeatAction, matrixUnit, hy]
    · simp
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [Matrix.diag_apply, diag, nsmul_eq_mul, mul_ite]

end Q473.MultTrace1755
