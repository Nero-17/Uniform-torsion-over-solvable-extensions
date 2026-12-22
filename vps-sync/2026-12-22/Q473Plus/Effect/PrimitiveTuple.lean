import Q473Plus.Effect.PrimitiveCode

namespace Q473Plus.Effect.Degree
open Payload

theorem primitive_tuple {L : Type} [Field L] [NumberField L] {n : ℕ} (x : Fin n → L) :
    ∃ α : L, IntermediateField.adjoin ℚ {α} = ⊤ ∧
      ∃ codes : Fin n → Payload.Coeff, (∀ i, value α (codes i) = x i) ∧
        ∀ (Ω : Type) [Field Ω] (σ : L →+* Ω) (i : Fin n),
          value (σ α) (codes i) = σ (x i) := by
  classical
  obtain ⟨α,hα⟩ := Field.exists_primitive_element ℚ L
  let c := fun i => Payload.encode α hα (x i)
  refine ⟨α,hα,fun i => (c i).val,fun i => (c i).property,?_⟩
  intro Ω _ σ i
  letI := σ.toAlgebra
  exact (value_map (L := Ω) α (c i).val).trans (congrArg σ (c i).property)

end Q473Plus.Effect.Degree
