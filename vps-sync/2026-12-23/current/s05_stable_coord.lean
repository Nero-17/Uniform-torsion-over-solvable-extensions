import Mathlib

namespace Q473.Stable

theorem coordinate_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : (Fin 4 → V) ≃ₗ[ℝ] (Fin 4 → V))
    (preserve : ∀ x, ∑ j, ‖G x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2)
    (i : Fin 4) (v : V) (j : Fin 4) :
    ‖G (Pi.single i v) j‖ ≤ ‖v‖ := by
  have h : ‖G (Pi.single i v) j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ k, ‖G (Pi.single i v) k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖G (Pi.single i v) k‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      _ = ∑ k, ‖(Pi.single i v : Fin 4 → V) k‖ ^ 2 := preserve _
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Pi.single_eq_of_ne hki]
        · simp
  nlinarith [norm_nonneg v]

end Q473.Stable
