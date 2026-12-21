import SearchLift19Wide

namespace Q473Plus.Effect.FiniteProof

variable {α : Type} [DecidableEq α]

def branchLookup80 (rows : List (α × ℕ × α)) (a : α) (t : ℕ) : Option (ℕ × α) :=
  (rows[t]?).bind fun row => if row.1 = a then some row.2 else none

theorem branchLookup80_iff (rows : List (α × ℕ × α)) (a : α) (t d : ℕ) (b : α) :
    branchLookup80 rows a t = some (d,b) ↔ rows[t]? = some (a,d,b) := by
  unfold branchLookup80
  cases h : rows[t]? with
  | none => simp
  | some row =>
    obtain ⟨src,e,c⟩ := row
    by_cases eq : src = a
    · subst src
      simp
    · simp [eq]

theorem branchLookup80_out (rows : List (α × ℕ × α)) (a : α) (t : ℕ)
    (ht : rows.length ≤ t) : branchLookup80 rows a t = none := by
  unfold branchLookup80
  rw [List.getElem?_eq_none ht]
  rfl

theorem branchLookup80_lt (rows : List (α × ℕ × α)) (a : α) (t d : ℕ) (b : α)
    (h : branchLookup80 rows a t = some (d,b)) : t < rows.length := by
  by_contra hn
  rw [branchLookup80_out rows a t (Nat.le_of_not_gt hn)] at h
  contradiction

theorem branchLookup80_reject (rows : List (α × ℕ × α)) (a : α) (t : ℕ)
    (ht : rows.length ≤ t) (u : Instruction (ℕ ⊕ α)) :
    branches19Check (branchLookup80 rows) a u t = false := by
  simp [branches19Check,branchLookup80_out rows a t ht]

#print axioms branchLookup80_iff
#print axioms branchLookup80_reject
end Q473Plus.Effect.FiniteProof
