import Mathlib

namespace Q473.CE74.Padic426
theorem unique_min_sum {ι : Type*} {p : ℕ} [Fact p.Prime]
    (S : Finset ι) (f : ι → ℚ) (i : ι) (hi : i ∈ S) (hn : f i ≠ 0)
    (h : ∀ j ∈ S, j ≠ i → f j ≠ 0 → padicValRat p (f i) < padicValRat p (f j)) :
    (∑ j ∈ S, f j) ≠ 0 ∧ padicValRat p (∑ j ∈ S, f j) = padicValRat p (f i) := by
  classical
  have aux (T : Finset ι) (ht : T ⊆ S.erase i) :
      (f i + ∑ j ∈ T, f j) ≠ 0 ∧
        padicValRat p (f i + ∑ j ∈ T, f j) = padicValRat p (f i) := by
    induction T using Finset.induction_on with
    | empty => simpa using hn
    | @insert j T hj ih =>
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp (ht (Finset.mem_insert_self j T))
      obtain ⟨nz, val⟩ := ih (fun k hk => ht (Finset.mem_insert_of_mem hk))
      rw [Finset.sum_insert hj, add_comm (f j), ← add_assoc]
      by_cases hz : f j = 0
      · rw [hz, add_zero]
        exact ⟨nz,val⟩
      have lt : padicValRat p (f i + ∑ k ∈ T, f k) < padicValRat p (f j) := by
        rw [val]
        exact h j hmem hne hz
      have ne : (f i + ∑ k ∈ T, f k) + f j ≠ 0 := by
        intro he
        rw [eq_neg_of_add_eq_zero_left he, padicValRat.neg] at lt
        exact lt_irrefl _ lt
      exact ⟨ne, (padicValRat.add_eq_of_lt ne nz hz lt).trans val⟩
  simpa only [Finset.add_sum_erase S f hi] using aux (S.erase i) (by exact fun _ hx => hx)

#print axioms unique_min_sum
end Q473.CE74.Padic426
