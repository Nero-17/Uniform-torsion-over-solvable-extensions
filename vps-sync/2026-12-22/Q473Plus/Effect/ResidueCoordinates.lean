import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Degree
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [CharZero K]

theorem exists_coordinate (a : L) (ha : IntermediateField.adjoin K {a} = ⊤) (x : L) :
    ∃ p : Polynomial K, p.degree < (minpoly K a).degree ∧ Polynomial.aeval a p = x := by
  classical
  have hx : x ∈ (IntermediateField.adjoin K {a}).toSubalgebra := by
    rw [ha]
    trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite K a), Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  refine ⟨p %ₘ minpoly K a, degree_modByMonic_lt _ (minpoly.monic
    (IsAlgebraic.of_finite K a).isIntegral), ?_⟩
  rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, minpoly.aeval, zero_mul, sub_zero]
  exact hp

end Q473Plus.Effect.Degree

