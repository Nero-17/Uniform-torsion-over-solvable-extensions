import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {Label β : Type} (label : β → Label) (branch : β → ℕ ⊕ (β × β))

def polarInstruction252 (x : β) : Instruction Label :=
  match branch x with
  | .inl d => .leaf d
  | .inr (l,r) => .split (label l) (label r)

theorem polarChildren252 (rank : β → ℕ)
    (decrease : ∀ x l r, branch x = .inr (l,r) → rank l < rank x ∧ rank r < rank x) :
    ∀ x c, c ∈ (plans (polarInstruction252 label branch x)).flatMap support →
      ∃ y, rank y < rank x ∧ label y = c := by
  intro x c hc
  cases h : branch x with
  | inl d => simp [polarInstruction252,h,plans,Machine.support] at hc
  | inr lr =>
    rcases lr with ⟨l,r⟩
    obtain ⟨hl,hr⟩ := decrease x l r h
    have hc' : c = label l ∨ c = label r := by
      simpa [polarInstruction252,h,plans,Machine.support] using hc
    rcases hc' with he | he
    · exact ⟨l,hl,he.symm⟩
    · exact ⟨r,hr,he.symm⟩

#print axioms polarChildren252
end Q473Plus.Effect.FiniteProof
