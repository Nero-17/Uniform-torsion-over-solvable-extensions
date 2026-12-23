import Mathlib

namespace Q473.CE74.A943
open IntermediateField

/-- The maximal finite subextension, with its degree and its inclusion property. -/
theorem maximal_relative_closure (F L : Type*) [Field F] [Field L] [Algebra F L]
    (N : ℕ) (bound : ∀ E : IntermediateField F L, FiniteDimensional F E →
      Module.finrank F E ≤ N) :
    ∃ D : IntermediateField F L, FiniteDimensional F D ∧
      (∀ E : IntermediateField F L, FiniteDimensional F E →
        Module.finrank F E ≤ Module.finrank F D ∧ E ≤ D) ∧
      D = algebraicClosure F L := by
  classical
  let P := fun n : ℕ => ∃ E : IntermediateField F L,
    FiniteDimensional F E ∧ Module.finrank F E = n
  have hb : FiniteDimensional F (⊥ : IntermediateField F L) := inferInstance
  obtain ⟨D, hD, hd⟩ := Nat.findGreatest_spec (P := P)
    (bound ⊥ hb) (show P _ from ⟨⊥, hb, rfl⟩)
  letI : FiniteDimensional F D := hD
  have maximal (E : IntermediateField F L) (hE : FiniteDimensional F E) :
      Module.finrank F E ≤ Module.finrank F D := by
    rw [hd]
    exact Nat.le_findGreatest (bound E hE) (show P _ from ⟨E, hE, rfl⟩)
  have contains (E : IntermediateField F L) (hE : FiniteDimensional F E) : E ≤ D := by
    letI : FiniteDimensional F E := hE
    have eq : D = D ⊔ E := IntermediateField.eq_of_le_of_finrank_le
      le_sup_left (maximal (D ⊔ E) inferInstance)
    exact le_sup_right.trans eq.ge
  refine ⟨D, hD, fun E he => ⟨maximal E he, contains E he⟩,
    le_antisymm (le_algebraicClosure F L D) ?_⟩
  intro x hx
  have hi : IsIntegral F x := hx
  exact contains (IntermediateField.adjoin F {x})
    (IntermediateField.adjoin.finiteDimensional hi) (mem_adjoin_simple_self F x)

end Q473.CE74.A943
