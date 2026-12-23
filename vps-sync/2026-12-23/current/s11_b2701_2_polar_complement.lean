import Mathlib

namespace Q473.S11.Polar2701
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem complement_projection (A : Submodule ℝ V) (T : V ≃ₗᵢ[ℝ] V)
    (hA : A.map T.toLinearEquiv.toLinearMap = A) :
    (∀ x ∈ Aᗮ, T x ∈ Aᗮ) ∧
    (∀ x : V, A.starProjection (T x) = T (A.starProjection x)) := by
  have forward : ∀ x ∈ A, T x ∈ A := by
    intro x hx
    exact hA ▸ (show T x ∈ A.map T.toLinearEquiv.toLinearMap from ⟨x, hx, rfl⟩)
  have perp : ∀ x ∈ Aᗮ, T x ∈ Aᗮ := by
    intro x hx y hy
    have hy' : y ∈ A.map T.toLinearEquiv.toLinearMap := by rw [hA]; exact hy
    obtain ⟨z, hz, he⟩ := hy'
    change T z = y at he
    subst y
    rw [T.inner_map_map]
    exact hx z hz
  refine ⟨perp, fun x => Submodule.eq_starProjection_of_mem_orthogonal
    (forward _ (Submodule.coe_mem (A.orthogonalProjectionOnto x))) ?_⟩
  rw [← map_sub]
  exact perp _ (Submodule.sub_starProjection_mem_orthogonal (K := A) x)

end Q473.S11.Polar2701
