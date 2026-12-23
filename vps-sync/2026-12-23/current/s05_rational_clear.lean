import Mathlib

namespace Q473.RationalClear

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
variable {R S : Type*} [Ring R] [Ring S]

def H (x : R) : M R := !![1, 0; x, 1]
def B (x : R) : M R := !![1, x; 0, 1]
def D (x y : R) : M R := !![x, 0; 0, y]
def A (a c : R) := H a * B c
def Ai (a c : R) := B (-c) * H (-a)

theorem entries (a c : R) : A a c = !![1, c; a, 1 + a*c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, H, B, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma hh (x : R) : H x * H (-x) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma bb (x : R) : B x * B (-x) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma dd (x y : R) (h : x*y = 1) (k : y*x = 1) :
    D x y * D y x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h, k]

lemma cancelTwo {G : Type*} [Monoid G] {a b c d : G}
    (h : a*d = 1) (k : b*c = 1) : a*b*(c*d) = 1 := by
  rw [mul_assoc, ← mul_assoc b, k, one_mul, h]

theorem clear [Algebra ℚ S] (ι : R →+* S) (a c p : ℤ) (hp : p ≠ 0) (Z : R) :
    let F : M R →+* M S := ι.mapMatrix
    let q := algebraMap ℚ S (p : ℚ)⁻¹
    let T := F (A (a : R) (c : R)) * F (H Z) * D q (p : S)
    let U := D (p : S) q * (F (H (-Z)) * F (Ai (a : R) (c : R)))
    T * U = 1 ∧ U * T = 1 ∧
    p • T = F (A (a : R) (c : R) * H Z * D 1 ((p : R)^2)) ∧
    p • U = F (D ((p : R)^2) 1 * (H (-Z) * Ai (a : R) (c : R))) := by
  intro F q T U
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hq : (p : S) * q = 1 := by
    simpa [q] using congrArg (algebraMap ℚ S) (mul_inv_cancel₀ hn)
  have hq' : q * (p : S) = 1 := by
    simpa [q] using congrArg (algebraMap ℚ S) (inv_mul_cancel₀ hn)
  have ha : A (a : R) (c : R) * Ai (a : R) (c : R) = 1 :=
    cancelTwo (hh _) (bb _)
  have hi : Ai (a : R) (c : R) * A (a : R) (c : R) = 1 := by
    apply cancelTwo
    · simpa using bb (-(c : R))
    · simpa using hh (-(a : R))
  have dh : p • D q (p : S) = F (D 1 ((p : R)^2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        D, zsmul_eq_mul, hq, pow_two]
  have di : p • D (p : S) q = F (D ((p : R)^2) 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        D, zsmul_eq_mul, hq, pow_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine cancelTwo ?_ (dd q (p : S) hq' hq)
    apply cancelTwo
    · rw [← map_mul, ha, map_one]
    · rw [← map_mul, hh, map_one]
  · apply cancelTwo (dd (p : S) q hq hq')
    apply cancelTwo
    · rw [← map_mul, show H (-Z) * H Z = 1 by simpa using hh (-Z), map_one]
    · rw [← map_mul, hi, map_one]
  · dsimp only [T]
    rw [← mul_smul_comm, dh, map_mul F (_ * _), map_mul F (A _ _)]
  · dsimp only [U]
    rw [← smul_mul_assoc, di, map_mul F (D _ _), map_mul F (H _)]

end Q473.RationalClear
