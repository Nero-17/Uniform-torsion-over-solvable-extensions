import Mathlib

namespace Q473.Reduce819

noncomputable section
variable {p : ℕ} [Fact p.Prime] (D : ℤ_[p])

def reduce : QuadraticAlgebra ℤ_[p] D 0 →+*
    QuadraticAlgebra (ZMod p) (PadicInt.toZMod D) 0 where
  toFun x := ⟨PadicInt.toZMod x.re, PadicInt.toZMod x.im⟩
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp

theorem reduce_pow (x : QuadraticAlgebra ℤ_[p] D 0) (n : ℕ) :
    reduce D (x ^ n) = reduce D x ^ n := map_pow _ _ _

theorem unit_iff (z : ℤ_[p]) : IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  change IsUnit z ↔ ¬ ¬ IsUnit z
  exact not_not.symm

theorem coordinates (x : QuadraticAlgebra ℤ_[p] D 0) :
    (IsUnit x.re ↔ (reduce D x).re ≠ 0) ∧
    (IsUnit x.im ↔ (reduce D x).im ≠ 0) :=
  ⟨unit_iff x.re, unit_iff x.im⟩

end
end Q473.Reduce819
