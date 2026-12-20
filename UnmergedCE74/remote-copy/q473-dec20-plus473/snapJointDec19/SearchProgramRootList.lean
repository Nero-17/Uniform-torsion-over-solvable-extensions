import SearchProgramRoot

open Q473Plus.Effect.Degree Q473Plus.Effect.Payload.GeometricFamily

namespace Q473Plus.Effect.SearchProgramRoot

variable {I : Type} [Encodable I] {D n : ℕ}

def labels (l : List I) (D : ℕ) : List ℕ :=
  l.flatMap fun i => (List.finRange D).map fun j => label (i, j)

theorem mem_labels_iff (l : List I) :
    n ∈ labels l D ↔ ∃ i ∈ l, ∃ j : Fin D, label (i, j) = n := by
  simp only [labels, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]

theorem index_mem (l : List I) (allI : ∀ i, i ∈ l)
    (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) :
    label (index i e lo hi) ∈ labels l D :=
  (mem_labels_iff l).2 ⟨i, allI i, (index i e lo hi).2, rfl⟩

variable {K : Type} [Field K] [CharZero K] {T : I → Type} [∀ i, Finite (T i)]
  (eqs : ∀ i, Set (MvPolynomial (T i) K))

theorem mem_recover (l : List I) (hn : n ∈ labels l D) :
    ∃ i ∈ l, ∃ e : ℕ, 1 ≤ e ∧ e ≤ D ∧
      rootFamily eqs D n = some (cutRanked (eqs i) e) := by
  obtain ⟨i, hi, j, rfl⟩ := (mem_labels_iff l).1 hn
  exact ⟨i, hi, j.val + 1, (degree_range (i, j)).1, j.isLt, by
    rw [rootFamily, read_label]
    rfl⟩

end Q473Plus.Effect.SearchProgramRoot
