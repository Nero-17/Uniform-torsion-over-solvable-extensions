import Mathlib

namespace Q473.CE74.RegularTrace1506

theorem radical_for_reject {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    (h : ¬ IsSemisimpleRing A) :
    (∃ x ∈ Ring.jacobson A, x ≠ 0) ∧
    (∀ x ∈ Ring.jacobson A, ∀ y : A, x * y ∈ Ring.jacobson A) ∧
    (∀ x ∈ Ring.jacobson A, IsNilpotent x) := by
  have art : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    apply h
    apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    exact Classical.byContradiction fun hne => hn ⟨x, hx, hne⟩
  · intro x hx y
    exact (Ring.jacobson A).mul_mem_right y hx
  · intro x hx
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
    refine ⟨n, ?_⟩
    have hz := Ideal.pow_mem_pow hx n
    rw [hn] at hz
    exact hz

end Q473.CE74.RegularTrace1506
