import Q473Plus.Effect.DegreeMaximum

namespace Q473Plus.Effect.Degree

def searchDegreeMax (D : ℕ) (b : ℕ → ℕ) : ℕ :=
  (Finset.range D).sup (fun i => b (i + 1))

theorem searchDegreeMax_eq (D : ℕ) (b : ℕ → ℕ) :
    searchDegreeMax D b = degreeMaximum D b := by
  unfold searchDegreeMax degreeMaximum
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact Finset.le_sup (f := b) (Finset.mem_Icc.mpr
      ⟨Nat.succ_pos i, Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩)
  · apply Finset.sup_le
    intro i hi
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hi
    cases i with
    | zero => omega
    | succ j =>
      exact Finset.le_sup (f := fun k : ℕ => b (k + 1))
        (Finset.mem_range.mpr (show j < D from hle))

def searchDegreeTotal {I : Type*} [Fintype I] (D : ℕ) (b : I → ℕ → ℕ) : ℕ :=
  ∑ i, searchDegreeMax D (b i)

theorem searchDegreeTotal_eq {I : Type*} [Fintype I] (D : ℕ) (b : I → ℕ → ℕ) :
    searchDegreeTotal D b = ∑ i, degreeMaximum D (b i) := by
  simp only [searchDegreeTotal, searchDegreeMax_eq]

end Q473Plus.Effect.Degree
