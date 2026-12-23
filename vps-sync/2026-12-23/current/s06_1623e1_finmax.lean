import Mathlib

namespace Q473.Grid1623.FinMax
variable {I : Type*} [Fintype I] (m r : I → ℕ)
    (A : ∀ i, Fin (m i) → Matrix (Fin (r i)) (Fin (r i)) ℤ)

noncomputable def value (i : I) (x : Fin (m i) → Fin (r i + 1)) : ℕ :=
  (Matrix.of (fun a b : Fin (r i) =>
    ∑ k : Fin (m i), ((x k).val : ℤ) * A i k a b)).det.natAbs

noncomputable def values : Finset ℕ :=
  insert 1 (Finset.univ.biUnion fun i : I =>
    Finset.univ.image (value m r A i))

theorem mem_values (n : ℕ) :
    n ∈ values m r A ↔ n = 1 ∨ ∃ i x, value m r A i x = n := by
  simp [values]

theorem inhabited_values : (values m r A).Nonempty :=
  ⟨1, (mem_values m r A 1).mpr (Or.inl rfl)⟩

theorem maximum_spec :
    let M := (values m r A).max' (inhabited_values m r A)
    0 < M ∧ (∀ i x, value m r A i x ≤ M) ∧
      (M = 1 ∨ ∃ i x, value m r A i x = M) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.le_max' _ 1 ((mem_values m r A 1).mpr (Or.inl rfl))
  · intro i x
    exact Finset.le_max' _ _ ((mem_values m r A _).mpr (Or.inr ⟨i, x, rfl⟩))
  · exact (mem_values m r A _).mp (Finset.max'_mem _ (inhabited_values m r A))

#print axioms mem_values
#print axioms maximum_spec
end Q473.Grid1623.FinMax
