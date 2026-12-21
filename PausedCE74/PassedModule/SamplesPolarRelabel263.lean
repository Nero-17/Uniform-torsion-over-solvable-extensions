import SearchChart
namespace Q473Plus.Effect.FiniteProof
variable {β : Type} (branch : β → ℕ ⊕ (β × β)) (bound : β → ℕ)

def polarRelabel263 (x : β) : ℕ ⊕ (β × β) :=
  match branch x with
  | .inl _ => .inl (bound x)
  | .inr p => .inr p

theorem polarRelabel263_right (x l r : β) :
    polarRelabel263 branch bound x = .inr (l,r) ↔ branch x = .inr (l,r) := by
  cases h : branch x <;> simp [polarRelabel263,h]

theorem polarRelabel263_left (x : β) (t : ℕ) :
    polarRelabel263 branch bound x = .inl t ↔ ∃ d, branch x = .inl d ∧ t = bound x := by
  cases h : branch x <;> simp [polarRelabel263,h,eq_comm]

#print axioms polarRelabel263_left
#print axioms polarRelabel263_right
end Q473Plus.Effect.FiniteProof
