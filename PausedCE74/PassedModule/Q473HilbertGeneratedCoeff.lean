import Q473Plus.Effect.FieldCode
import Q473HilbertChartFirst

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

noncomputable def hilbertGeneratedEncodable473 {K : Type} [Field K] [NumberField K]
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) : Encodable K := by
  classical
  let code := Payload.encode α gen
  have left : Function.LeftInverse (Payload.value α) (fun x => (code x).val) :=
    fun x => (code x).property
  exact Encodable.ofLeftInverse _ _ left

noncomputable def hilbertGeneratedField473 {K : Type} [Field K] [NumberField K]
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) :
    {f : Coeff // Payload.Represents f α} := by
  classical
  exact Payload.fieldCode α gen _ rfl

theorem hilbert_generated_coefficients473 {K : Type} [Field K] [NumberField K]
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) :
    Payload.Represents (hilbertGeneratedField473 α gen).val α ∧
    ∀ x : K, ∃ c : Coeff, Payload.value α c = x := by
  classical
  exact ⟨(hilbertGeneratedField473 α gen).property, fun x => ⟨(Payload.encode α gen x).val, (Payload.encode α gen x).property⟩⟩

end Q473Plus.Effect.Payload
