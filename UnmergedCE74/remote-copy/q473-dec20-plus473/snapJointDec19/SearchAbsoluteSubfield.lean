import SearchAbsolute
import SearchSubfields

namespace Q473Plus.Effect.FiniteProof
variable {K : Type} [Field K] [NumberField K]

theorem absoluteSubfield_hit
    (L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F}) :
    ∃ i, absoluteAccept i = true ∧
      ∃ e : AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] L.val,
        Set.range (fun z => (e z : AlgebraicClosure K)) = (L.val : Set (AlgebraicClosure K)) := by
  letI : FiniteDimensional K L.val := L.property
  letI : NumberField L.val := NumberField.of_module_finite K L.val
  obtain ⟨i, hi, ⟨e⟩⟩ := absoluteNumberField_hit L.val
  refine ⟨i, hi, e, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨z, rfl⟩
    exact (e z).property
  · intro hx
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    exact ⟨z, congrArg Subtype.val hz⟩

#print axioms absoluteSubfield_hit
end Q473Plus.Effect.FiniteProof
