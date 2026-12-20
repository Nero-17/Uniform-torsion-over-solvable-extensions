import Mathlib

namespace Q473Plus.Main08

variable {R : Type*} [CommRing R]

/-- Coefficient matrix of [zA,Bσ] when z=a+bω and σ(z)=a-bω. -/
def mixed (a b ω : R) (A B : Matrix (Fin 2) (Fin 2) R) :=
  (a + b * ω) • (A * B) - (a - b * ω) • (B * A)

def traceless (x y z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![x, y; z, -x]

theorem mixed_formula (a b ω x y z t u v : R) :
    let A := traceless x y z
    let B := traceless t u v
    mixed a b ω A B =
      a • (A * B - B * A) + (b * ω * Matrix.trace (A * B)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixed, traceless, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, smul_eq_mul] <;> ring

theorem mixed_omega (a b ω : R) (A : Matrix (Fin 2) (Fin 2) R) :
    mixed a b ω A (ω • (1 : Matrix (Fin 2) (Fin 2) R)) =
      (2 * b * ω ^ 2) • A := by
  rw [mixed, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- The last identity clears the denominator in the half-subtraction. -/
theorem mixed_generators (a b ω : R) :
    let H := traceless (1 : R) 0 0
    let E := traceless (0 : R) 1 0
    let F := traceless (0 : R) 0 1
    mixed a b ω H H = (2 * b * ω) • (1 : Matrix (Fin 2) (Fin 2) R) ∧
    mixed a b ω H E = (2 * a) • E ∧
    mixed a b ω H F = (-2 * a) • F ∧
    (2 : R) • mixed a b ω E F - mixed a b ω H H = (2 * a) • H := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mixed, traceless, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      smul_eq_mul] <;> ring

end Q473Plus.Main08
