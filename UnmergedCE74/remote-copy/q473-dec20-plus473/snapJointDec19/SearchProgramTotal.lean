import SearchProgramCount
import SearchProgramMax

namespace Q473Plus.Effect.FiniteProof
open Machine Degree
variable {α I : Type} [DecidableEq α] [Fintype I]
    (root : I → ℕ → α) (parse : I → ℕ → ℕ → Option (α × List (Strata α)))
    (D : ℕ)
    (halt : ∀ i e, 1 ≤ e → e ≤ D → CanPost (parse i e) (root i e))

theorem searchProgramBound_eq_total :
    searchProgramBound root parse D halt =
      searchDegreeTotal D (fun i e => (searchProgramOutput root parse D halt i e).2) :=
  (searchDegreeTotal_eq D (fun i e => (searchProgramOutput root parse D halt i e).2)).symm

theorem searchProgramBound_le (U : ℕ)
    (cap : ∀ i e (lo : 1 ≤ e) (hi : e ≤ D),
      postBound (parse i e) (root i e) (halt i e lo hi) ≤ U) :
    searchProgramBound root parse D halt ≤ Fintype.card I * U := by
  rw [searchProgramBound_eq_total]
  unfold searchDegreeTotal
  calc
    _ ≤ ∑ _i : I, U := by
      apply Finset.sum_le_sum
      intro i _
      unfold searchDegreeMax
      apply Finset.sup_le
      intro j hj
      have hi : j + 1 ≤ D := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      exact (searchProgramOutput_spec root parse D halt i (j + 1)
        (Nat.succ_pos j) hi).2.le.trans (cap i (j + 1) (Nat.succ_pos j) hi)
    _ = Fintype.card I * U := by simp

theorem searchProgramBound_zero
    (emptyHalt : ∀ i e, 1 ≤ e → e ≤ 0 → CanPost (parse i e) (root i e)) :
    searchProgramBound root parse 0 emptyHalt = 0 := by
  rw [searchProgramBound_eq_total]
  simp [searchDegreeTotal, searchDegreeMax]

#print axioms searchProgramBound_le
end Q473Plus.Effect.FiniteProof
