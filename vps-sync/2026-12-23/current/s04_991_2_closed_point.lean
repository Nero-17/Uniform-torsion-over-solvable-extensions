import Mathlib

namespace Q473.S04.ClosedPoint

open MvPolynomial

variable {k : Type*} [Field k] (A : Type*) [Field A] [Algebra k A] [IsAlgClosed A]
  {C : Type*} [Field C] [Algebra k C] {σ : Type*} [Finite σ]

/-- One specialization preserves the entire vanishing ideal of the original tuple. -/
theorem specialize (x : σ → C) :
    ∃ y : σ → A, ∀ p : MvPolynomial σ k, aeval x p = 0 → aeval y p = 0 := by
  have hp : (vanishingIdeal k {x}).IsPrime := inferInstance
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hp.ne_top
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal A hm
  rw [hy] at hle
  exact ⟨y, fun p h => (mem_vanishingIdeal_singleton_iff y p).mp
    (hle ((mem_vanishingIdeal_singleton_iff x p).mpr h))⟩

theorem closed_point {ι : Type*} (f : ι → MvPolynomial σ k)
    (h : ∃ x : σ → C, ∀ i, aeval x (f i) = 0) :
    ∃ y : σ → A, ∀ i, aeval y (f i) = 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := specialize (k := k) A x
  exact ⟨y, fun i => hy (f i) (hx i)⟩

end Q473.S04.ClosedPoint
