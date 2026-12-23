import Mathlib

namespace Q473.CE74

theorem missing_commute2638 {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] (D F : LieIdeal K L)
    (minimal : IsAtom F) (missing : ¬ F ≤ D) :
    D ⊓ F = ⊥ ∧
    (∀ x ∈ D, ∀ y ∈ F, ⁅x, y⁆ = (0 : L)) ∧
    ∀ x ∈ D, (LieAlgebra.ad K L x).comp F.toSubmodule.subtype = 0 := by
  have h : D ⊓ F = ⊥ := by
    apply minimal.2
    exact lt_of_le_not_ge inf_le_right (fun hle => missing (hle.trans inf_le_left))
  have comm : ∀ x ∈ D, ∀ y ∈ F, ⁅x, y⁆ = (0 : L) := by
    intro x hx y hy
    have hm : ⁅x, y⁆ ∈ D ⊓ F :=
      ⟨lie_mem_left K L D x y hx, F.lie_mem hy⟩
    rw [h] at hm
    simpa using hm
  refine ⟨h, comm, ?_⟩
  intro x hx
  apply LinearMap.ext
  intro y
  exact comm x hx y.val y.property

end Q473.CE74

#print axioms Q473.CE74.missing_commute2638
