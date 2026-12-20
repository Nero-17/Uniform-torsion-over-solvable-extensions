import ChartQuotient

namespace Cartier473

variable {A : Type*} [CommRing A]

/-- Check both inclusions modulo the equations of the ambient chart.
The finite generators are for the actual power, retaining multiplicities. -/
theorem chart_power_sup_iff_generators (J K H : Ideal A) (n : ℕ)
    (s t : Finset A) (hs : Ideal.span (↑s : Set A) = K ^ n)
    (ht : Ideal.span (↑t : Set A) = H) :
    K ^ n ⊔ J = H ⊔ J ↔
      (∀ x ∈ s, x ∈ H ⊔ J) ∧ (∀ y ∈ t, y ∈ K ^ n ⊔ J) := by
  constructor
  · intro e
    constructor
    · intro x hx
      rw [← e]
      apply (show K ^ n ≤ K ^ n ⊔ J from le_sup_left)
      rw [← hs]
      exact Ideal.subset_span hx
    · intro y hy
      rw [e]
      apply (show H ≤ H ⊔ J from le_sup_left)
      rw [← ht]
      exact Ideal.subset_span hy
  · rintro ⟨a, b⟩
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rw [← hs]
      exact Ideal.span_le.mpr (fun x hx => a x hx)
    · refine sup_le ?_ le_sup_right
      rw [← ht]
      exact Ideal.span_le.mpr (fun y hy => b y hy)

theorem chart_hyperplane_of_generators (J K : Ideal A) (h : A) (N : ℕ)
    (s : Finset A) (hs : Ideal.span (↑s : Set A) = K ^ (2 * N))
    (forward : ∀ x ∈ s, x ∈ Ideal.span {h} ⊔ J)
    (backward : h ∈ K ^ (2 * N) ⊔ J) :
    (Ideal.map (Ideal.Quotient.mk J) K) ^ (2 * N) =
      Ideal.span {Ideal.Quotient.mk J h} := by
  classical
  apply chart_quotient_hyperplane
  apply (chart_power_sup_iff_generators J K (Ideal.span {h}) (2 * N)
    s {h} hs (by simp)).mpr
  exact ⟨forward, by simpa using backward⟩

end Cartier473
