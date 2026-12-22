import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Degree

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [CharZero K]

theorem exists_primitive_degree :
    ∃ a : L, IntermediateField.adjoin K {a} = ⊤ ∧ (minpoly K a).Monic ∧
      (minpoly K a).Separable ∧ (minpoly K a).natDegree = Module.finrank K L := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K L
  exact ⟨a, ha, minpoly.monic (Algebra.IsSeparable.isIntegral K a),
    Algebra.IsSeparable.isSeparable K a,
    (Field.primitive_element_iff_minpoly_natDegree_eq K a).mp ha⟩

end Q473Plus.Effect.Degree

