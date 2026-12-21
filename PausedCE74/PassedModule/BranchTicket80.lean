import BranchLookup80

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α]

theorem branchTicket80_iff (rows : List (α × ℕ × α)) (a : α) (t d : ℕ) (b : α) :
    branches19Check (branchLookup80 rows) a (.branches d (.inr b)) t = true ↔
      branchLookup80 rows a t = some (d,b) := by
  constructor
  · intro ok
    cases he : branchLookup80 rows a t with
    | none => simp [branches19Check,he] at ok
    | some pair =>
      obtain ⟨e,c⟩ := pair
      simp [branches19Check,he] at ok
      obtain ⟨rfl,rfl⟩ := ok
      rfl
  · exact branches19Check_pass (branchLookup80 rows) a t d b

theorem branchTicket80_mem (rows : List (α × ℕ × α)) (a : α) (d : ℕ) (b : α) :
    (a,d,b) ∈ rows ↔ ∃ t, t < rows.length ∧
      branches19Check (branchLookup80 rows) a (.branches d (.inr b)) t = true := by
  constructor
  · intro member
    obtain ⟨j,he⟩ := List.mem_iff_get.mp member
    refine ⟨j.val,j.isLt,(branchTicket80_iff rows a j.val d b).mpr ?_⟩
    apply (branchLookup80_iff rows a j.val d b).mpr
    rw [List.getElem?_eq_getElem j.isLt]
    exact congrArg some he
  · rintro ⟨t,ht,yes⟩
    have row := (branchLookup80_iff rows a t d b).mp ((branchTicket80_iff rows a t d b).mp yes)
    rw [List.getElem?_eq_getElem ht] at row
    exact List.mem_iff_get.mpr ⟨⟨t,ht⟩,Option.some.inj row⟩

theorem branchTicket80_distinct (rows : List (α × ℕ × α)) (a : α) (d e : ℕ) (b c : α)
    (left : (a,d,b) ∈ rows) (right : (a,e,c) ∈ rows) (ne : d ≠ e) :
    ∃ t u, t < rows.length ∧ u < rows.length ∧ t ≠ u ∧
      branches19Check (branchLookup80 rows) a (.branches d (.inr b)) t = true ∧
      branches19Check (branchLookup80 rows) a (.branches e (.inr c)) u = true := by
  obtain ⟨t,ht,h⟩ := (branchTicket80_mem rows a d b).mp left
  obtain ⟨u,hu,k⟩ := (branchTicket80_mem rows a e c).mp right
  refine ⟨t,u,ht,hu,?_,h,k⟩
  intro eq
  subst u
  have x := (branchTicket80_iff rows a t d b).mp h
  have y := (branchTicket80_iff rows a t e c).mp k
  exact ne (congrArg Prod.fst (Option.some.inj (x.symm.trans y)))

#print axioms branchTicket80_mem
#print axioms branchTicket80_distinct
end Q473Plus.Effect.FiniteProof
