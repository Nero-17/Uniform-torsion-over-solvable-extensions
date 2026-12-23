import Mathlib

namespace Q473.Unimod1623

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem abs_det_of_inverse (X Y : Matrix n n ℤ) (h : X * Y = 1) :
    |X.det| = 1 := by
  have hxy : X.det * Y.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hu : IsUnit X.det :=
    ⟨⟨X.det, Y.det, hxy, (mul_comm _ _).trans hxy⟩, rfl⟩
  rcases Int.isUnit_iff.mp hu with hp | hm
  · simp [hp]
  · simp [hm]

theorem transport (A U V Ui Vi : Matrix n n ℤ)
    (hU : Ui * U = 1) (hV : V * Vi = 1) (D : ℤ) :
    |(V * A * Ui).det| = |A.det| ∧
    (A.det ≠ 0 → (V * A * Ui).det ≠ 0) ∧
    (|A.det| ≤ D → |(V * A * Ui).det| ≤ D) := by
  have he : |(V * A * Ui).det| = |A.det| := by
    rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul,
      abs_det_of_inverse V Vi hV, abs_det_of_inverse Ui U hU, one_mul, mul_one]
  refine ⟨he, ?_, fun h => he.le.trans h⟩
  intro ha hz
  rw [hz, abs_zero] at he
  exact ha (abs_eq_zero.mp he.symm)

end Q473.Unimod1623
