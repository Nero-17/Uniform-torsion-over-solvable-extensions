import SamplesReachablePlans65
import SearchCode

namespace Q473Plus.Effect.FiniteProof
open Machine

theorem polarParseStep247 {Label β : Type} [Encodable Label]
    (verify : Label → Instruction Label → ℕ → Bool)
    (label : β → Label) (relation : β → β → Prop)
    (u : β → Instruction Label) (t : β → ℕ)
    (yes : ∀ x, verify (label x) (u x) (t x) = true)
    (children : ∀ x c, c ∈ (plans (u x)).flatMap support →
      ∃ y, relation y x ∧ label y = c) :
    ∀ x, ∃ j ps, parseCode verify j = some (label x,ps) ∧
      ∀ c ∈ ps.flatMap support, ∃ y, relation y x ∧ label y = c := by
  intro x
  refine ⟨Encodable.encode (label x,u x,t x),plans (u x),?_,children x⟩
  unfold parseCode
  rw [Encodable.encodek]
  simp [yes x]

#print axioms polarParseStep247
end Q473Plus.Effect.FiniteProof
