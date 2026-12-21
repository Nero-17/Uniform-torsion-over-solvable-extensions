import BranchShift83
import BranchAppend80

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

theorem branchShiftCheck83 (left right : List (α × ℕ × α)) (a : α)
    (u : Instruction (ℕ ⊕ α)) (t : ℕ) :
    branches19Check (branchLookup80 (left ++ right)) a u (left.length + t) =
      branches19Check (branchLookup80 right) a u t := by
  unfold branches19Check
  rw [branchShift83]

theorem branchShiftPass83 (left right : List (α × ℕ × α)) (a : α)
    (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (ok : branches19Check (branchLookup80 right) a u t = true) :
    branches19Check (branchLookup80 (left ++ right)) a u (left.length + t) = true :=
  (branchShiftCheck83 left right a u t).trans ok

theorem branchShiftPair83 (left right : List (α × ℕ × α)) (a : α)
    (u v : Instruction (ℕ ⊕ α)) (s t : ℕ)
    (h : branches19Check (branchLookup80 left) a u s = true)
    (k : branches19Check (branchLookup80 right) a v t = true) :
    s < left.length + t ∧
    branches19Check (branchLookup80 (left ++ right)) a u s = true ∧
    branches19Check (branchLookup80 (left ++ right)) a v (left.length + t) = true := by
  have lt : s < left.length := by
    by_contra hn
    rw [branchLookup80_reject left a s (Nat.le_of_not_gt hn) u] at h
    contradiction
  refine ⟨lt_of_lt_of_le lt (Nat.le_add_right _ _),?_,branchShiftPass83 left right a v t k⟩
  unfold branches19Check at h ⊢
  rw [branchAppend80 left right a s lt]
  exact h

theorem branchShiftEmpty83 (left : List (α × ℕ × α)) (a : α)
    (u : Instruction (ℕ ⊕ α)) (t : ℕ) :
    branches19Check (branchLookup80 (left ++ [])) a u (left.length + t) = false := by
  rw [branchShiftCheck83]
  exact branchLookup80_reject [] a t (Nat.zero_le _) u

#print axioms branchShiftPair83
#print axioms branchShiftEmpty83
end Q473Plus.Effect.FiniteProof
