import Q473.Fields.Assembly

namespace Q473.LowerPart1.RealGen
open Q473.Fields IntermediateField

variable (K : Type*) [Field K]

noncomputable def generated (x : AlgebraicClosure K) : Set (AlgebraicClosure K) :=
  ↑(IntermediateField.adjoin K {x})

def finiteOver (S : Set (AlgebraicClosure K)) : Prop :=
  ∃ E : IntermediateField K (AlgebraicClosure K), (E : Set (AlgebraicClosure K)) = S ∧
    FiniteDimensional K E

theorem finite (h : ℕ) : ∀ x ∈ solvableLayer K h, finiteOver K (generated K x) := by
  intro x _
  exact ⟨IntermediateField.adjoin K {x}, rfl,
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩

theorem gen (h : ℕ) : ∀ x ∈ solvableLayer K h, x ∈ generated K x ∧
    generated K x ⊆ (solvableLayer K h : Set (AlgebraicClosure K)) := by
  intro x hx
  refine ⟨mem_adjoin_simple_self K x, ?_⟩
  change IntermediateField.adjoin K {x} ≤ solvableLayer K h
  exact adjoin_simple_le_iff.mpr hx

end Q473.LowerPart1.RealGen
