import Q473Plus.Effect.Tensor

namespace Q473Plus.Effect.Swap

variable {N : Type} [Fintype N] {n : ℕ} {d : Fin n → ℕ}
    (e : ∀ i, Fin (d i) → Fin (d i) → Matrix N N ℂ)
    (m : Fin n → ℕ)
    (orth : ∀ i j, i ≠ j → ∀ a b c f, e i a b * e j c f = 0)

include orth in
theorem trace_term_vanish_ce74 (r i j : Fin n) (h : r ≠ i ∨ r ≠ j)
    (a c : Fin (d i)) (b f : Fin (d j)) :
    (∑ u, ∑ v, pairMatrix (e r u v) ((m r : ℂ)⁻¹ • e r v u)) *
      pairMatrix (e i a c) (e j b f) = 0 := by
  simp only [Finset.sum_mul, pairMatrix_mul, Matrix.smul_mul]
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  rcases h with hi | hj
  · rw [orth r i hi]
    ext ⟨x,y⟩ ⟨z,w⟩
    simp [pairMatrix]
  · rw [orth r j hj]
    ext ⟨x,y⟩ ⟨z,w⟩
    simp [pairMatrix]

include orth in
theorem trace_cross_zero_ce74 (i j : Fin n) (h : i ≠ j)
    (a c : Fin (d i)) (b f : Fin (d j)) :
    (∑ r, ∑ u, ∑ v, pairMatrix (e r u v) ((m r : ℂ)⁻¹ • e r v u)) *
      pairMatrix (e i a c) (e j b f) = 0 := by
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro r _
  refine trace_term_vanish_ce74 e m orth r i j ?_ a c b f
  by_cases hr : r = i
  · exact .inr (fun hri => h (hr.symm.trans hri))
  · exact .inl hr

include orth in
theorem trace_same_restrict_ce74 (i : Fin n) (a c b f : Fin (d i)) :
    (∑ r, ∑ u, ∑ v, pairMatrix (e r u v) ((m r : ℂ)⁻¹ • e r v u)) *
      pairMatrix (e i a c) (e i b f) =
    (∑ u, ∑ v, pairMatrix (e i u v) ((m i : ℂ)⁻¹ • e i v u)) *
      pairMatrix (e i a c) (e i b f) := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · intro r _ hr
    exact trace_term_vanish_ce74 e m orth r i i (.inl hr) a c b f
  · simp

end Q473Plus.Effect.Swap

