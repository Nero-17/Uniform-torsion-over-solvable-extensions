import Mathlib

namespace Q473StrataClosure

open IntermediateField

/-- CE74, lines 945–946. A single uniform bound on the finite subextensions
of the function field makes the relative constant field finite. -/
theorem finiteConstantsOfDegreeBound (F K : Type*) [Field F] [Field K] [Algebra F K]
    (N : ℕ) (bound : ∀ D : IntermediateField F K, FiniteDimensional F D →
      Module.finrank F D ≤ N) :
    FiniteDimensional F (algebraicClosure F K) := by
  classical
  let P : ℕ → Prop := fun m => ∃ D : IntermediateField F K,
    FiniteDimensional F D ∧ Module.finrank F D = m
  have hbot : FiniteDimensional F (⊥ : IntermediateField F K) := inferInstance
  obtain ⟨D, hD, hd⟩ := Nat.findGreatest_spec (P := P)
    (bound ⊥ hbot) (show P _ from ⟨⊥, hbot, rfl⟩)
  letI : FiniteDimensional F D := hD
  have heq : algebraicClosure F K = D := by
    apply le_antisymm _ (le_algebraicClosure F K D)
    intro x hx
    have hx' : IsIntegral F x := hx
    letI : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
      IntermediateField.adjoin.finiteDimensional hx'
    let E := D ⊔ IntermediateField.adjoin F {x}
    have hE : FiniteDimensional F E := by unfold E; infer_instance
    have hle : Module.finrank F E ≤ Module.finrank F D := by
      rw [hd]
      exact Nat.le_findGreatest (bound E hE) (show P _ from ⟨E, hE, rfl⟩)
    have de : D = E := IntermediateField.eq_of_le_of_finrank_le
      (show D ≤ E from le_sup_left) hle
    rw [de]
    exact (show IntermediateField.adjoin F {x} ≤ E from le_sup_right)
      (IntermediateField.subset_adjoin F {x} (Set.mem_singleton x))
  rw [heq]
  exact hD

end Q473StrataClosure
