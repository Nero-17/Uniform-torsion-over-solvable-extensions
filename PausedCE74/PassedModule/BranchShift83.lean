import BranchLookup80

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

theorem branchShift83 (left right : List (α × ℕ × α)) (a : α) (t : ℕ) :
    branchLookup80 (left ++ right) a (left.length + t) = branchLookup80 right a t := by
  unfold branchLookup80
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem branchRecover83 (left right : List (α × ℕ × α)) (a : α) (j d : ℕ) (b : α)
    (later : left.length ≤ j)
    (hit : branchLookup80 (left ++ right) a j = some (d,b)) :
    j = left.length + (j - left.length) ∧ j - left.length < right.length ∧
      right[j - left.length]? = some (a,d,b) ∧
      branchLookup80 right a (j - left.length) = some (d,b) := by
  have eq := Nat.add_sub_of_le later
  have back : branchLookup80 right a (j - left.length) = some (d,b) := by
    rw [← branchShift83 left right a (j - left.length),eq]
    exact hit
  exact ⟨eq.symm,branchLookup80_lt right a _ d b back,
    (branchLookup80_iff right a _ d b).mp back,back⟩

#print axioms branchShift83
#print axioms branchRecover83
end Q473Plus.Effect.FiniteProof
