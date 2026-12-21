import ExpSummable65

namespace Q473Plus.Lie
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_hasSum65 (ι : A →+* T) (cont : Continuous ι)
    (hp : ‖(p : ℚ_[p])‖ < 1) (a : A) :
    HasSum (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ •
      (ι ((p : ℤ_[p]) ^ 2 • a)) ^ i) (exp (ι ((p : ℤ_[p]) ^ 2 • a))) := by
  rw [NormedSpace.exp_eq_tsum ℚ_[p]]
  exact (exp_summable65 ι cont hp a).hasSum

end Q473Plus.Lie
