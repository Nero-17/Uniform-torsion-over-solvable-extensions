import s05_prime_scan
import s05_prime_conditional

namespace Q473.PrimeScan

def search (C B : ℕ) : ℕ :=
  if h : C < (scan B).length then B else search C (B + 1)
termination_by Nat.nth good C + 1 - B
decreasing_by
  have hn : ¬ Nat.nth good C < B := fun he => h ((valid_index_iff B C).2 he)
  omega

def stop (C : ℕ) : ℕ := search C 0

private theorem search_gap (C n B : ℕ) (h : B + n = Nat.nth good C + 1) :
    search C B = Nat.nth good C + 1 := by
  induction n generalizing B with
  | zero =>
    have hs := (valid_index_iff B C).2 (by omega)
    rw [search, dif_pos hs]
    omega
  | succ n ih =>
    have hs : ¬ C < (scan B).length := by
      rw [valid_index_iff]
      omega
    rw [search, dif_neg hs]
    exact ih (B+1) (by omega)

theorem stop_eq (C : ℕ) : stop C = Nat.nth good C + 1 :=
  search_gap C (Nat.nth good C + 1) 0 (Nat.zero_add _)

theorem stop_minimal (C B : ℕ) : C < (scan B).length ↔ stop C ≤ B := by
  rw [valid_index_iff, stop_eq]
  omega

private theorem increasing (C : ℕ) : StrictMono (Nat.nth good) :=
  (Q473.CE74.PrimeSearch.ascending C).2

theorem stop_length (C : ℕ) : (scan (stop C)).length = C + 1 := by
  have lo := (stop_minimal C (stop C)).2 le_rfl
  have hi : ¬ C + 1 < (scan (stop C)).length := by
    rw [valid_index_iff, stop_eq]
    exact not_lt_of_ge (Nat.succ_le_of_lt (increasing C (Nat.lt_succ_self C)))
  omega

theorem last_max (C : ℕ) :
    (scan (stop C))[C]'(by rw [stop_length]; omega) = Nat.nth good C ∧
    ∀ p ∈ scan (stop C), p ≤ Nat.nth good C := by
  constructor
  · exact scan_get _ _ _
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    rw [scan_get]
    apply (increasing C).monotone
    rw [stop_length] at hi
    omega

end Q473.PrimeScan
