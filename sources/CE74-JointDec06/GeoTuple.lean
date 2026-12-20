import Mathlib

namespace Q473

open Module LinearMap

variable {K V W U G : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- Differential of the ordered deck tuple and its coefficient map. -/
theorem deckTupleCoefficientKernel (d : G → V →ₗ[K] W) (e : G)
    (coeff : (G → W) →ₗ[K] U)
    (frames : ∀ g, ker (d g) = ker (d e))
    (rankEq : finrank K (range (coeff.comp (LinearMap.pi d))) =
      finrank K (range (LinearMap.pi d))) :
    ker (LinearMap.pi d) = ker (d e) ∧
    finrank K (range (LinearMap.pi d)) = finrank K (range (d e)) ∧
    ker (coeff.comp (LinearMap.pi d)) = ker (d e) := by
  have ht : ker (LinearMap.pi d) = ker (d e) := by
    ext x
    constructor
    · intro hx
      exact mem_ker.mpr (congrFun (mem_ker.mp hx) e)
    · intro hx
      apply mem_ker.mpr
      funext g
      exact mem_ker.mp (show x ∈ ker (d g) from (frames g).symm ▸ hx)
  have h₁ := (LinearMap.pi d).finrank_range_add_finrank_ker
  have h₂ := (d e).finrank_range_add_finrank_ker
  have h₃ := (coeff.comp (LinearMap.pi d)).finrank_range_add_finrank_ker
  refine ⟨ht, ?_, ?_⟩
  · rw [ht] at h₁
    omega
  · rw [← ht]
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      rw [mem_ker, comp_apply, mem_ker.mp hx, map_zero]
    · omega

end Q473
