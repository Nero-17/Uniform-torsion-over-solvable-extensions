import BranchLookup80

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

theorem branchAppend80 (rows extra : List (α × ℕ × α)) (a : α) (t : ℕ)
    (ht : t < rows.length) :
    branchLookup80 (rows ++ extra) a t = branchLookup80 rows a t := by
  unfold branchLookup80
  rw [List.getElem?_append_left ht]

theorem branchAppendHit80 (rows extra : List (α × ℕ × α)) (a : α) (t d : ℕ) (b : α)
    (hit : branchLookup80 rows a t = some (d,b)) :
    branchLookup80 (rows ++ extra) a t = some (d,b) := by
  rw [branchAppend80 rows extra a t (branchLookup80_lt rows a t d b hit)]
  exact hit

theorem branchAppendNew80 (rows : List (α × ℕ × α)) (a : α) (d : ℕ) (b : α)
    (extra : List (α × ℕ × α)) :
    branchLookup80 (rows ++ (a,d,b) :: extra) a rows.length = some (d,b) := by
  apply (branchLookup80_iff _ a rows.length d b).mpr
  rw [List.getElem?_append_right (le_refl rows.length),Nat.sub_self]
  rfl

theorem branchAppendLast80 (rows extra : List (α × ℕ × α)) (a : α) (d : ℕ) (b : α) :
    branchLookup80 ((rows ++ [(a,d,b)]) ++ extra) a rows.length = some (d,b) := by
  rw [List.append_assoc]
  exact branchAppendNew80 rows a d b extra

theorem branchEmpty80 (a : α) (d : ℕ) (b : α) :
    branchLookup80 [(a,d,b)] a 0 = some (d,b) :=
  branchAppendNew80 [] a d b []

#print axioms branchAppendHit80
#print axioms branchAppendNew80
end Q473Plus.Effect.FiniteProof
