import Mathlib

namespace Q473.Basis819
open QuadraticAlgebra

variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem coordinates (x : QuadraticAlgebra ℤ_[p] D 0) :
    ∃! c : ℤ_[p] × ℤ_[p], c.1 • (1 : QuadraticAlgebra ℤ_[p] D 0) +
      c.2 • QuadraticAlgebra.omega = x := by
  refine ⟨(x.re, x.im), QuadraticAlgebra.re_smul_add_im_smul x, ?_⟩
  intro c h
  apply Prod.ext
  · simpa using congrArg (fun y : QuadraticAlgebra ℤ_[p] D 0 => y.re) h
  · simpa using congrArg (fun y : QuadraticAlgebra ℤ_[p] D 0 => y.im) h

theorem conjugate_coordinates (x : QuadraticAlgebra ℤ_[p] D 0) :
    ((star x).re, (star x).im) = (x.re, -x.im) := by
  simp

theorem power_coordinates (x : QuadraticAlgebra ℤ_[p] D 0) (n : ℕ) :
    ((x ^ 0).re, (x ^ 0).im) = (1, 0) ∧
    (x ^ (n + 1)).re = (x ^ n).re * x.re + D * (x ^ n).im * x.im ∧
    (x ^ (n + 1)).im = (x ^ n).re * x.im + (x ^ n).im * x.re := by
  simp [pow_succ]

end Q473.Basis819
