import Mathlib

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem prefix_position_regroup_R06 {n : ℕ}
    (indices : List (Option (Fin n)))
    (pref : Fin indices.length → List ℕ)
    (short : ∀ j, (pref j).length < n)
    (label : ∀ j, indices.get j = some ⟨(pref j).length, short j⟩)
    (bound : Option (Fin n) → ℕ) (cost : Fin indices.length → ℕ) :
    (∑ j : Fin indices.length, min (bound (indices.get j)) (cost j)) =
      ∑ i : Fin n, ∑ j : Fin indices.length,
        if (pref j).length = i.val then min (bound (some i)) (cost j) else 0 := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin indices.length)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [label j, Finset.sum_eq_single (⟨(pref j).length, short j⟩ : Fin n)]
  · simp
  · intro i _ ne
    exact (if_neg (fun eq => ne (Fin.ext eq.symm))).symm.symm
  · simp

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

