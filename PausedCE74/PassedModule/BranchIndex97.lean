import BranchCommon83
namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

private theorem indexHit97 (xs : List α) (x : α) (t : ℕ) (hn : xs.Nodup) :
    xs[t]? = some x ↔ x ∈ xs ∧ t = xs.idxOf x := by
  induction xs generalizing t with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,hn'⟩ := List.nodup_cons.mp hn
    by_cases eq : x = y
    · subst x
      cases t with
      | zero => simp
      | succ t =>
        have no : ys[t]? ≠ some y := by
          intro h
          by_cases ht : t < ys.length
          · rw [List.getElem?_eq_getElem ht] at h
            exact hy (List.mem_iff_get.mpr ⟨⟨t,ht⟩,Option.some.inj h⟩)
          · rw [List.getElem?_eq_none (Nat.le_of_not_gt ht)] at h
            contradiction
        simp [no]
    · have rev := Ne.symm eq
      cases t with
      | zero => simp [List.idxOf_cons,eq,rev]
      | succ t => simpa [List.idxOf_cons,eq,rev] using ih t hn'

theorem branchTicket97_iff (targets : List (α × ℕ × α)) (a : α) (t d : ℕ) (b : α) :
    branches19Check (branchLookup80 (branchCommon83 targets)) a (.branches d (.inr b)) t = true ↔
      (a,d,b) ∈ targets ∧ t = (branchCommon83 targets).idxOf (a,d,b) := by
  have hn : (branchCommon83 targets).Nodup := List.nodup_dedup targets
  rw [branchTicket80_iff,branchLookup80_iff,indexHit97 _ _ _ hn,
    branchCommonMem83]

theorem branchTicket97_unique (targets : List (α × ℕ × α)) (a : α) (d : ℕ) (b : α)
    (mem : (a,d,b) ∈ targets) :
    ∃! t, branches19Check (branchLookup80 (branchCommon83 targets)) a (.branches d (.inr b)) t = true :=
  ⟨(branchCommon83 targets).idxOf (a,d,b),(branchTicket97_iff targets a _ d b).mpr ⟨mem,rfl⟩,
    fun t h => ((branchTicket97_iff targets a t d b).mp h).2⟩

theorem branchTicket97_missing (targets : List (α × ℕ × α)) (a : α) (d : ℕ) (b : α)
    (miss : (a,d,b) ∉ targets) (t : ℕ) :
    branches19Check (branchLookup80 (branchCommon83 targets)) a (.branches d (.inr b)) t = false := by
  cases h : branches19Check (branchLookup80 (branchCommon83 targets)) a (.branches d (.inr b)) t with
  | false => rfl
  | true => exact (miss ((branchTicket97_iff targets a t d b).mp h).1).elim

#print axioms branchTicket97_unique
end Q473Plus.Effect.FiniteProof
