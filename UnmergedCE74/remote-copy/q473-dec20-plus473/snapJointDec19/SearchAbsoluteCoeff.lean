import SearchAbsolute
import Q473Plus.Effect.FieldCode

namespace Q473Plus.Effect.FiniteProof
open Payload

theorem absoluteRoot_generates (i : ℕ) (h : absoluteAccept i = true) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
    IntermediateField.adjoin ℚ {AdjoinRoot.root (absoluteRational i)} = ⊤ := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
  let b := AdjoinRoot.powerBasis ((absoluteAccept_spec i).mp h).2.ne_zero
  apply top_unique
  intro x _
  have hx : x ∈ Algebra.adjoin ℚ ({b.gen} : Set (AdjoinRoot (absoluteRational i))) := by
    exact (le_of_eq b.adjoin_gen_eq_top.symm) (show x ∈ (⊤ : Subalgebra ℚ
      (AdjoinRoot (absoluteRational i))) from trivial)
  exact (Algebra.adjoin_le (S := (IntermediateField.adjoin ℚ
    {AdjoinRoot.root (absoluteRational i)}).toSubalgebra)
    (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))) hx

noncomputable def absoluteRootCoeff (i : ℕ) (h : absoluteAccept i = true) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
    letI := absoluteNumberField i h
    {f : Coeff // Payload.Represents f (AdjoinRoot.root (absoluteRational i))} := by
  classical
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
  letI := absoluteNumberField i h
  exact Payload.fieldCode _ (absoluteRoot_generates i h) _ rfl

#print axioms absoluteRoot_generates
#print axioms absoluteRootCoeff
end Q473Plus.Effect.FiniteProof
