import Mathlib

namespace Q473.CE74.A943
open Polynomial IntermediateField

theorem s04_943_primitive_minpoly {F L : Type*} [Field F] [Field L]
    [Algebra F L] [CharZero F] (D : IntermediateField F L)
    (hD : FiniteDimensional F D) :
    ∃ a : D, F⟮(a : L)⟯ = D ∧
      minpoly F (a : L) = minpoly F a ∧
      (minpoly F (a : L)).Monic ∧
      (minpoly F (a : L)).Separable ∧
      (minpoly F (a : L)).natDegree = Module.finrank F D ∧
      aeval (a : L) (minpoly F (a : L)) = 0 := by
  letI : FiniteDimensional F D := hD
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F D
  have hi : IsIntegral F a := IsIntegral.of_finite F a
  have hp : minpoly F (a : L) = minpoly F a :=
    minpoly.algHom_eq D.val D.val.injective a
  have hg : F⟮(a : L)⟯ = D := by
    apply le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr a.property)
    have hle : F⟮a⟯ ≤ (F⟮(a : L)⟯).comap D.val :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (show (a : L) ∈ F⟮(a : L)⟯ from IntermediateField.mem_adjoin_simple_self F _)
    rw [ha] at hle
    intro x hx
    exact hle (show (⟨x, hx⟩ : D) ∈ (⊤ : IntermediateField F D) from trivial)
  refine ⟨a, hg, hp, ?_, ?_, ?_, minpoly.aeval F (a : L)⟩
  · rw [hp]
    exact minpoly.monic hi
  · rw [hp]
    exact Algebra.IsSeparable.isSeparable F a
  · rw [hp, ← IntermediateField.adjoin.finrank hi, ha,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq]

end Q473.CE74.A943
