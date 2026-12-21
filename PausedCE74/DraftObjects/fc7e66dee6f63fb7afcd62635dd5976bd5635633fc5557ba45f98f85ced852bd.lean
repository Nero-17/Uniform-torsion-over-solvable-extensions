import Mathlib

namespace Cartier473

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- On a double overlap, x and y denote the restrictions of the
coordinates normalized at i and k respectively. -/
theorem chart_linear_transition (a x y : ι → R) (k : ι)
    (h : ∀ j, x j = x k * y j) :
    (∑ j, a j * x j) = x k * (∑ j, a j * y j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j, mul_left_comm]

/-- Normalization at i gives the inverse transition factor y i.
Thus the two restricted equations generate the same ideal. -/
theorem chart_linear_span (a x y : ι → R) (i k : ι)
    (hi : x i = 1) (h : ∀ j, x j = x k * y j) :
    Ideal.span ({∑ j, a j * x j} : Set R) =
      Ideal.span ({∑ j, a j * y j} : Set R) := by
  have hinv : y i * x k = 1 := by rw [mul_comm, ← h i, hi]
  have hy : ∀ j, y j = y i * x j := by
    intro j
    rw [h j, ← mul_assoc, hinv, one_mul]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, chart_linear_transition a x y k h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, chart_linear_transition a y x i hy]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

end Cartier473
