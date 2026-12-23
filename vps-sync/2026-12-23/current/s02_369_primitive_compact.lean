import Mathlib

namespace Q473.Primitive369

theorem primitive_compact (ℓ : ℕ) [Fact ℓ.Prime]
    {I J : Type*} [Finite I] [Finite J] (S : J → Finset I) :
    IsCompact {x : J → I → ℤ_[ℓ] | ∀ j, ∃ i ∈ S j, ‖x j i‖ = 1} := by
  let C (j : J) (i : I) := {x : J → I → ℤ_[ℓ] | ‖x j i‖ = 1}
  have hc (j : J) (i : I) : IsClosed (C j i) := by
    have he : Continuous (fun x : J → I → ℤ_[ℓ] => x j i) :=
      (continuous_apply i).comp (continuous_apply j)
    exact isClosed_eq he.norm continuous_const
  have h : {x : J → I → ℤ_[ℓ] | ∀ j, ∃ i ∈ S j, ‖x j i‖ = 1} =
      ⋂ j, ⋃ i ∈ S j, C j i := by
    ext x
    simp [C]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_biUnion_finset fun i _ => hc j i).isCompact

end Q473.Primitive369
