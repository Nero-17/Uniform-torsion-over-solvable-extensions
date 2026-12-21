import Mathlib

namespace Q473Plus.Cad

noncomputable def rootLift (e : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t / e) * z

theorem rootLift_continuous (e : ℕ) (z : ℂ) : Continuous (rootLift e z) := by
  unfold rootLift
  fun_prop

theorem rootLift_zero (e : ℕ) (z : ℂ) : rootLift e z 0 = z := by
  simp [rootLift]

theorem rootLift_one (e : ℕ) (z : ℂ) :
    rootLift e z 1 = Complex.exp (2 * Real.pi * Complex.I / e) * z := by
  simp [rootLift]

theorem rootLift_ne_zero (e : ℕ) {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    rootLift e z t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) hz

theorem rootLift_pow {e : ℕ} (he : e ≠ 0) (z : ℂ) (t : ℝ) :
    rootLift e z t ^ e = Complex.exp (2 * Real.pi * Complex.I * t) * z ^ e := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  rw [rootLift, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  field_simp

theorem rootLift_primitive {e : ℕ} (he : e ≠ 0) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / e)) e := by
  apply Complex.isPrimitiveRoot_exp
  exact he

end Q473Plus.Cad
