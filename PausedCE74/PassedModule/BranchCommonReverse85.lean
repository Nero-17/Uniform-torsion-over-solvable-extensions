import BranchCommon83

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

theorem branchCommonReverse85 (targets : List (α × ℕ × α)) (a : α)
    (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (ok : branches19Check (branchLookup80 (branchCommon83 targets)) a u t = true) :
    ∃ d b, u = .branches d (.inr b) ∧
      (branchCommon83 targets)[t]? = some (a,d,b) ∧
      ∃ j : Fin targets.length, targets.get j = (a,d,b) := by
  cases hr : branchLookup80 (branchCommon83 targets) a t with
  | none => simp [branches19Check,hr] at ok
  | some pair =>
    obtain ⟨d,b⟩ := pair
    cases u <;> simp only [branches19Check,hr,Bool.false_eq_true,decide_eq_true_eq] at ok
    obtain ⟨eqd,eqb⟩ := ok
    have mem := (branchCommonTicket83 targets a d b).mpr
      ⟨t,branchLookup80_lt _ a t d b hr,branches19Check_pass _ a t d b hr⟩
    exact ⟨d,b,by rw [eqd,eqb],(branchLookup80_iff _ a t d b).mp hr,List.mem_iff_get.mp mem⟩

theorem branchCommonOriginal85 (occ : α → ℕ → Prop) (targets : List (α × ℕ × α))
    (source : ∀ a d b, (a,d,b) ∈ targets → ∃ rows : List (α × ℕ × α),
      (∀ x e c, (x,e,c) ∈ rows → Branches19Tables occ x e c) ∧
      ∃ t, branches19Check (branchLookup80 rows) a (.branches d (.inr b)) t = true)
    (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (ok : branches19Check (branchLookup80 (branchCommon83 targets)) a u t = true) :
    ∃ d b, u = .branches d (.inr b) ∧ Branches19Tables occ a d b ∧
      ∃ rows : List (α × ℕ × α), ∃ j, rows[j]? = some (a,d,b) ∧
        branches19Check (branchLookup80 rows) a u j = true := by
  obtain ⟨d,b,rfl,_,j,he⟩ := branchCommonReverse85 targets a u t ok
  obtain ⟨rows,valid,k,yes⟩ := source a d b (List.mem_iff_get.mpr ⟨j,he⟩)
  have hit := (branchTicket80_iff rows a k d b).mp yes
  exact ⟨d,b,rfl,branchTables80 occ rows valid a k d b hit,
    rows,k,(branchLookup80_iff rows a k d b).mp hit,yes⟩

#print axioms branchCommonReverse85
#print axioms branchCommonOriginal85
end Q473Plus.Effect.FiniteProof
