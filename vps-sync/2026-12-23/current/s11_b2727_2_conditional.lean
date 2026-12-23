import Mathlib

namespace Q473.CE74.Deck2727B

open Module LinearMap

/-- At a common general point, the tuple differential has the indicated
components and the coefficient differential factors through it. -/
theorem differential_kernels
    {K V W U I : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U]
    (e : I) (D : I → V →ₗ[K] W) (T : V →ₗ[K] (I → W))
    (C : (I → W) →ₗ[K] U)
    (components : ∀ x i, T x i = D i x)
    (frames : ∀ i, ker (D i) = ker (D e))
    (rank_eq : finrank K (range (C.comp T)) = finrank K (range T)) :
    ker T = ker (D e) ∧ ker (C.comp T) = ker (D e) := by
  have ht : ker T = ker (D e) := by
    ext x
    constructor
    · intro hx
      rw [mem_ker] at hx ⊢
      rw [← components, hx]
      rfl
    · intro hx
      rw [mem_ker]
      funext i
      rw [components]
      exact mem_ker.mp (show x ∈ ker (D i) by rw [frames]; exact hx)
  have inc : ker T ≤ ker (C.comp T) := by
    intro x hx
    rw [mem_ker] at hx ⊢
    rw [comp_apply, hx, map_zero]
  have dim : finrank K (ker T) = finrank K (ker (C.comp T)) := by
    have h₁ := T.finrank_range_add_finrank_ker
    have h₂ := (C.comp T).finrank_range_add_finrank_ker
    omega
  exact ⟨ht, (Submodule.eq_of_le_of_finrank_eq inc dim).symm.trans ht⟩

end Q473.CE74.Deck2727B
