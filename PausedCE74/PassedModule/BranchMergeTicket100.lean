import BranchIndex97
namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

theorem branchMergeTicket100 (occ : α → ℕ → Prop)
    (tables : List (List (α × ℕ × α)))
    (valid : ∀ table ∈ tables, ∀ a d b, (a,d,b) ∈ table → Branches19Tables occ a d b) :
    (∀ a d b, (a,d,b) ∈ tables.flatten →
      ∃ table : List (α × ℕ × α),
        (∀ y e c, (y,e,c) ∈ table → Branches19Tables occ y e c) ∧
        ∃ t, branches19Check (branchLookup80 table) a (.branches d (.inr b)) t = true) ∧
    (∀ table ∈ tables, table ⊆ tables.flatten) ∧
    (∀ a d b, (∃ table ∈ tables, ∃ t,
        branches19Check (branchLookup80 table) a (.branches d (.inr b)) t = true) ↔
      ∃! t, branches19Check (branchLookup80 (branchCommon83 tables.flatten)) a
        (.branches d (.inr b)) t = true) := by
  refine ⟨?_,?_,?_⟩
  · intro a d b h
    obtain ⟨table,mem,row⟩ := List.mem_flatten.mp h
    obtain ⟨t,_,yes⟩ := (branchTicket80_mem table a d b).mp row
    exact ⟨table,valid table mem,t,yes⟩
  · intro table mem row h
    exact List.mem_flatten.mpr ⟨table,mem,h⟩
  · intro a d b
    constructor
    · rintro ⟨table,mem,t,yes⟩
      have hit := (branchTicket80_iff table a t d b).mp yes
      exact branchTicket97_unique tables.flatten a d b (List.mem_flatten.mpr
        ⟨table,mem,(branchTicket80_mem table a d b).mpr
          ⟨t,branchLookup80_lt table a t d b hit,yes⟩⟩)
    · rintro ⟨t,yes,_⟩
      obtain ⟨table,mem,row⟩ := List.mem_flatten.mp ((branchTicket97_iff tables.flatten a t d b).mp yes).1
      obtain ⟨j,_,hit⟩ := (branchTicket80_mem table a d b).mp row
      exact ⟨table,mem,j,hit⟩

#print axioms branchMergeTicket100
end Q473Plus.Effect.FiniteProof
