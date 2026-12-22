import Mathlib

namespace Q473Plus.Effect.Degree

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I]

theorem positive_word (n m : I → ℕ) (x : ∀ i, Fin (n i) → K)
    (hm : ∀ i, 0 < m i)
    (h : Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) K)
    (ht : ¬ Algebra.IsAlgebraic k K) :
    0 < ∑ i, m i * n i := by
  by_contra bad
  have empty : (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact bad ((Nat.mul_pos (hm i) (Nat.zero_lt_of_lt j.isLt)).trans_le
      (Finset.single_le_sum (f := fun a => m a * n a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  rw [empty, IntermediateField.adjoin_empty] at h
  exact ht (Algebra.IsAlgebraic.trans k (⊥ : IntermediateField k K) K)

end Q473Plus.Effect.Degree

