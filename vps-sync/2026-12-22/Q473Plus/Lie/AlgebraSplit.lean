import Q473Plus.Lie.GeometricTrace

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes Matrix

variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {E : Subalgebra ℂ (Matrix N N ℂ)} {e dual : I → Matrix N N ℂ}

theorem trace_semisimple (h : TraceBases E e dual) : IsSemisimpleRing E := by
  letI : IsArtinianRing E := IsArtinianRing.of_finite ℂ _
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply eq_bot_iff.mpr
  intro a ha
  change a = 0
  apply Subtype.ext
  ext i j
  rw [← h.expand a.val a.property i j]
  change (∑ t, (a.val * dual t).trace * e t i j) = 0
  apply Finset.sum_eq_zero
  intro t _
  let b : E := ⟨dual t,h.dual_mem t⟩
  have hb : b * a ∈ Ring.jacobson E := Ideal.mul_mem_left _ b ha
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_jacobson E
  have nil : IsNilpotent (b*a) := by
    refine ⟨n,?_⟩
    have z := Ideal.pow_mem_pow hb n
    rw [hn] at z
    exact z
  have nz : IsNilpotent (dual t * a.val) := nil.map E.val
  rw [trace_mul_comm,(Matrix.isNilpotent_trace_of_isNilpotent nz).eq_zero,zero_mul]

theorem trace_split (h : TraceBases E e dual) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (E ≃ₐ[ℂ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  letI := trace_semisimple h
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ E

end Q473Plus.Effect.Swap
