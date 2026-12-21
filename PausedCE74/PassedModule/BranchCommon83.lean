import BranchTicket80
import BranchSound80

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

def branchCommon83 (targets : List (α × ℕ × α)) : List (α × ℕ × α) :=
  targets.dedup

theorem branchCommonMem83 (targets : List (α × ℕ × α)) (a : α) (d : ℕ) (b : α) :
    (a,d,b) ∈ branchCommon83 targets ↔ (a,d,b) ∈ targets := by
  simp [branchCommon83]

theorem branchCommonTicket83 (targets : List (α × ℕ × α)) (a : α) (d : ℕ) (b : α) :
    (a,d,b) ∈ targets ↔ ∃ t, t < (branchCommon83 targets).length ∧
      branches19Check (branchLookup80 (branchCommon83 targets)) a (.branches d (.inr b)) t = true := by
  rw [← branchTicket80_mem,branchCommonMem83]

theorem branchCommonValid83 (occ : α → ℕ → Prop) (targets : List (α × ℕ × α))
    (source : ∀ a d b, (a,d,b) ∈ targets → ∃ rows : List (α × ℕ × α),
      (∀ x e c, (x,e,c) ∈ rows → Branches19Tables occ x e c) ∧
      ∃ t, branches19Check (branchLookup80 rows) a (.branches d (.inr b)) t = true)
    (a : α) (d : ℕ) (b : α) (member : (a,d,b) ∈ branchCommon83 targets) :
    Branches19Tables occ a d b := by
  obtain ⟨rows,valid,t,yes⟩ := source a d b ((branchCommonMem83 targets a d b).mp member)
  exact branchTables80 occ rows valid a t d b ((branchTicket80_iff rows a t d b).mp yes)

theorem branchCommonExtract83 (occ : α → ℕ → Prop) (targets : List (α × ℕ × α))
    (source : ∀ a d b, (a,d,b) ∈ targets → ∃ rows : List (α × ℕ × α),
      (∀ x e c, (x,e,c) ∈ rows → Branches19Tables occ x e c) ∧
      ∃ t, branches19Check (branchLookup80 rows) a (.branches d (.inr b)) t = true) :
    ∃ rows : List (α × ℕ × α), rows.Nodup ∧
      (∀ x e c, (x,e,c) ∈ rows → Branches19Tables occ x e c) ∧
      ∀ a d b, (a,d,b) ∈ targets ↔ ∃ t, t < rows.length ∧
        branches19Check (branchLookup80 rows) a (.branches d (.inr b)) t = true :=
  ⟨branchCommon83 targets,List.nodup_dedup targets,branchCommonValid83 occ targets source,
    branchCommonTicket83 targets⟩

#print axioms branchCommonExtract83
end Q473Plus.Effect.FiniteProof
