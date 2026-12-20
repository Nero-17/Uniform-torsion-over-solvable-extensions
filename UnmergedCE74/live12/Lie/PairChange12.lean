import PairBasis12
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace Q473Plus.Lie.Primes

variable {B : Type} [AddCommGroup B] {m n : ℕ}
    (b : Module.Basis (Fin m) ℤ B) (c : Module.Basis (Fin n) ℤ B)

theorem betti_change_entry12 (L : Type) [Field L] (i : Fin m) (j : Fin n) :
    (b.baseChange L).toMatrix (c.baseChange L) i j = ((b.toMatrix c i j : ℤ) : L) := by
  simp [Module.Basis.toMatrix_apply, Module.Basis.baseChange_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def]

theorem betti_change_pair12 (p : ℕ) [Fact p.Prime] :
    (b.baseChange ℂ).toMatrix (c.baseChange ℂ) = (b.toMatrix c).map (Int.castRingHom ℂ) ∧
    (b.baseChange ℚ_[p]).toMatrix (c.baseChange ℚ_[p]) =
      (b.toMatrix c).map (Int.castRingHom ℚ_[p]) := by
  constructor
  · ext i j
    exact betti_change_entry12 b c ℂ i j
  · ext i j
    exact betti_change_entry12 b c ℚ_[p] i j

end Q473Plus.Lie.Primes
