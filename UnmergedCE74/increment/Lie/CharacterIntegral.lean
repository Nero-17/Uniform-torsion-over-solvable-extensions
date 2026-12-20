import LieActual473Near

namespace Q473Plus.Lie.Nearby
open Matrix

/-- A single integral representative for all the character equations.
The pivot coordinate is a unit, even before reduction. -/
theorem character_integral_pivot {L I : Type} [NormedField L] {d : ℕ}
    (A : I → Matrix (Fin d) (Fin d) L) (χ : I → L)
    (w : Fin d → L) (hw : w ≠ 0)
    (eigen : ∀ u, A u *ᵥ w = χ u • w) :
    ∃ (v : Fin d → L) (j : Fin d) (c : L), c ≠ 0 ∧ v = c • w ∧
      v j = 1 ∧ (∀ i, ‖v i‖ ≤ 1) ∧ (∀ u, A u *ᵥ v = χ u • v) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun a => ‖w a‖)
    ⟨i, Finset.mem_univ i⟩
  have pos : 0 < ‖w j‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi) (hj i (Finset.mem_univ i))
  have nz := norm_pos_iff.mp pos
  refine ⟨(w j)⁻¹ • w, j, (w j)⁻¹, inv_ne_zero nz, rfl, ?_, ?_, ?_⟩
  · exact inv_mul_cancel₀ nz
  · intro a
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ pos, mul_one]
    exact hj a (Finset.mem_univ a)
  · intro u
    rw [Matrix.mulVec_smul, eigen, smul_comm]

end Q473Plus.Lie.Nearby
