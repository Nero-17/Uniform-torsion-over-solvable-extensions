import Mathlib

open scoped Matrix

namespace GramExpand1361

variable {S : Type*} [Ring S] [Algebra ℚ S] [StarRing S]

def A (S : Type*) [Ring S] [Algebra ℚ S] (a c : ℤ) : Matrix (Fin 2) (Fin 2) S :=
  !![1, (c : ℚ) • (1 : S); (a : ℚ) • (1 : S), (1 + (a : ℚ) * c) • (1 : S)]

def H (Z : S) : Matrix (Fin 2) (Fin 2) S := !![1, 0; Z, 1]

def D (S : Type*) [Ring S] [Algebra ℚ S] (p : ℤ) : Matrix (Fin 2) (Fin 2) S :=
  !![(p : ℚ)⁻¹ • (1 : S), 0; 0, (p : ℚ) • (1 : S)]

def T (a c p : ℤ) (Z : S) := A S a c * H Z * D S p

def u (a : ℤ) : ℚ := 1 + (a : ℚ)^2
def v (a c : ℤ) : ℚ := (a : ℚ) + c * u a
def w (a c : ℤ) : ℚ := 1 + 2 * (a : ℚ) * c + u a * (c : ℚ)^2

set_option maxHeartbeats 1600000 in
theorem gram_expand (a c p : ℤ) (hp : p ≠ 0) (Z : S) :
    (T a c p Z)ᴴ * T a c p Z =
      !![((p : ℚ)^2)⁻¹ • (u a • (1 : S) + v a c • Z + v a c • star Z +
            w a c • (star Z * Z)), v a c • (1 : S) + w a c • star Z;
         v a c • (1 : S) + w a c • Z, ((p : ℚ)^2 * w a c) • (1 : S)] := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, A, H, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, u, v, w] <;>
    match_scalars <;> (try field_simp [hp']) <;> ring

end GramExpand1361
