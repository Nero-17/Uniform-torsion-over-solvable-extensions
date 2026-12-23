import Mathlib

namespace Q473.Inner2751

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Differentiate commutation on each vector. The inner curves are
parametrised so that their tangent action is the adjoint action. -/
theorem centralizer
    (zeroCentre : ∀ z : L, (∀ y : L, ⁅z, y⁆ = 0) → z = 0)
    [FiniteDimensional ℂ L] (e : L ≃ₗ[ℂ] E) (F : L ≃ₗ[ℂ] L)
    (bracket : ∀ x y : L, F ⁅x, y⁆ = ⁅F x, F y⁆)
    (inner : L → ℂ → L → L)
    (tangent : ∀ x y, HasDerivAt (fun t => e (inner x t y)) (e ⁅x, y⁆) (0 : ℂ))
    (commute : ∀ x t y, F (inner x t y) = inner x t (F y)) :
    ∀ x, F x = x := by
  letI : FiniteDimensional ℂ E := Module.Finite.equiv e
  let linear := (e.symm.trans (F.trans e)).toLinearMap.toContinuousLinearMap
  have coord (z : L) : linear (e z) = e (F z) := by simp [linear]
  have intertwine (x y : L) : F ⁅x, y⁆ = ⁅x, F y⁆ := by
    have h : HasDerivAt (fun t => linear (e (inner x t y)))
        (linear (e ⁅x, y⁆)) (0 : ℂ) :=
      linear.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (tangent x y)
    have he : (fun t => linear (e (inner x t y))) = (fun t => e (inner x t (F y))) := by
      funext t
      rw [coord, commute]
    rw [he, coord] at h
    exact e.injective (h.unique (tangent x (F y)))
  intro x
  apply sub_eq_zero.mp
  apply zeroCentre
  intro z
  obtain ⟨y, rfl⟩ := F.surjective z
  rw [sub_lie, ← bracket, intertwine, sub_self]

end Q473.Inner2751