import BranchTicket80
import BranchSound80

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

def branchFilter83 (rows : List (α × ℕ × α)) (a : α) :=
  rows.filter (fun row => decide (row.1 = a))

theorem branchFilterMem83 (rows : List (α × ℕ × α)) (a x : α) (d : ℕ) (b : α) :
    (x,d,b) ∈ branchFilter83 rows a ↔ (x,d,b) ∈ rows ∧ x = a := by
  simp [branchFilter83]

theorem branchFilterTicket83 (rows : List (α × ℕ × α)) (a x : α) (d : ℕ) (b : α) :
    (∃ t, t < (branchFilter83 rows a).length ∧
      branches19Check (branchLookup80 (branchFilter83 rows a)) x (.branches d (.inr b)) t = true) ↔
    x = a ∧ ∃ j, j < rows.length ∧
      branches19Check (branchLookup80 rows) x (.branches d (.inr b)) j = true := by
  rw [← branchTicket80_mem,← branchTicket80_mem,branchFilterMem83,and_comm]

theorem branchFilterBack83 (rows : List (α × ℕ × α)) (a x : α) (d : ℕ) (b : α) (t : ℕ)
    (hit : branchLookup80 (branchFilter83 rows a) x t = some (d,b)) :
    x = a ∧ ∃ j, j < rows.length ∧ rows[j]? = some (x,d,b) := by
  obtain ⟨eq,j,lt,yes⟩ := (branchFilterTicket83 rows a x d b).mp
    ⟨t,branchLookup80_lt _ x t d b hit,(branchTicket80_iff _ x t d b).mpr hit⟩
  exact ⟨eq,j,lt,(branchLookup80_iff rows x j d b).mp
    ((branchTicket80_iff rows x j d b).mp yes)⟩

theorem branchFilterSound83 (occ : α → ℕ → Prop) (rows : List (α × ℕ × α)) (a : α)
    (valid : ∀ x d b, (x,d,b) ∈ rows → Branches19Tables occ x d b)
    (x : α) (t d : ℕ) (b : α) (hit : branchLookup80 (branchFilter83 rows a) x t = some (d,b)) :
    Branches19Tables occ x d b :=
  branchTables80 occ (branchFilter83 rows a)
    (fun y e c h => valid y e c ((branchFilterMem83 rows a y e c).mp h).1) x t d b hit

#print axioms branchFilterTicket83
#print axioms branchFilterSound83
end Q473Plus.Effect.FiniteProof
