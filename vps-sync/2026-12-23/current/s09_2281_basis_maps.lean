import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q473.CE74.BasisMaps2281
open Module

variable {R M I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {T V : Submodule R M}

def multiply (δ : R) (hδ : ∀ x ∈ V, δ • x ∈ T) : V →ₗ[R] T :=
  (δ • (LinearMap.id : M →ₗ[R] M)).restrict hδ

theorem basis_maps (h : T ≤ V) (δ : R) (hδ : ∀ x ∈ V, δ • x ∈ T)
    (f : M →ₗ[R] M) (ht : ∀ x ∈ T, f x ∈ T) (hv : ∀ x ∈ V, f x ∈ V)
    (t : Basis I R T) (v : Basis J R V) :
    let A := LinearMap.toMatrix t v (Submodule.inclusion h)
    let C := LinearMap.toMatrix v t (multiply δ hδ)
    let X := LinearMap.toMatrix v v (f.restrict hv)
    let Y := LinearMap.toMatrix t t (f.restrict ht)
    C * A = δ • (1 : Matrix I I R) ∧ X * A = A * Y := by
  have left : (multiply δ hδ).comp (Submodule.inclusion h) =
      δ • (LinearMap.id : T →ₗ[R] T) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  have right : (f.restrict hv).comp (Submodule.inclusion h) =
      (Submodule.inclusion h).comp (f.restrict ht) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  dsimp only
  constructor
  · rw [← LinearMap.toMatrix_comp, left, map_smul, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, right]

end Q473.CE74.BasisMaps2281
