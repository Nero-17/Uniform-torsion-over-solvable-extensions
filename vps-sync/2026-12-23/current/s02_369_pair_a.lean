import Mathlib

namespace Q473.CE74.OrbitBall
open Matrix Set

/-- Index the square column matrices by all choices of a tuple of conjugates.
Full rank means one such minor is nonzero at each parameter. Over a local
field the coefficients of norm at most one are integral. -/
theorem uniform_ball {X K I n : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedField K] [Fintype n] [DecidableEq n]
    (A : I → X → Matrix n n K) (hc : ∀ i, Continuous (A i))
    (hr : ∀ x, ∃ i, (A i x).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, ∀ y : n → K, ‖y‖ < r →
      ∃ i : I, ∃ c : n → K, (∀ j, ‖c j‖ ≤ 1) ∧ A i x *ᵥ c = y := by
  let U : I → Set (X × (n → K)) := fun i =>
    {p | ‖(A i p.1).adjugate *ᵥ p.2‖ < ‖(A i p.1).det‖}
  have ho : IsOpen (⋃ i, U i) := by
    refine isOpen_iUnion fun i => ?_
    have h : Continuous (fun p : X × (n → K) => A i p.1) :=
      (hc i).comp continuous_fst
    exact isOpen_lt (h.matrix_adjugate.matrix_mulVec continuous_snd).norm
      h.matrix_det.norm
  have hsub : (univ : Set X) ×ˢ ({0} : Set (n → K)) ⊆ ⋃ i, U i := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    have e : y = 0 := hy
    subst y
    obtain ⟨i, hi⟩ := hr x
    exact mem_iUnion.mpr ⟨i, by simp [U, norm_pos_iff, hi]⟩
  obtain ⟨u, v, _, hv, hu, hz, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton ho hsub
  obtain ⟨r, hrpos, hrv⟩ := Metric.isOpen_iff.mp hv 0 (hz (mem_singleton _))
  refine ⟨r, hrpos, fun x y hy => ?_⟩
  have hyv : y ∈ v := hrv (by simpa [Metric.mem_ball] using hy)
  have hp : (x, y) ∈ ⋃ i, U i := huv ⟨hu (mem_univ x), hyv⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  let M := A i x
  change ‖M.adjugate *ᵥ y‖ < ‖M.det‖ at hi
  have hd := lt_of_le_of_lt (norm_nonneg _) hi
  refine ⟨i, M.det⁻¹ • (M.adjugate *ᵥ y), ?_, ?_⟩
  · intro j
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hd, mul_one]
    exact (norm_le_pi_norm (M.adjugate *ᵥ y) j).trans hi.le
  · change M *ᵥ _ = y
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      inv_smul_smul₀ (norm_pos_iff.mp hd)]

end Q473.CE74.OrbitBall
