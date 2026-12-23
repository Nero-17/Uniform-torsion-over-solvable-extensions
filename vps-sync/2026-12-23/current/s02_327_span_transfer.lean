import Mathlib

namespace Q473.CE74

theorem span_transfer327 {R V I J : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : V →ₗ[R] V) (g : I → V →ₗ[R] V) (gen : J → V) (A : Submodule R V)
    (h : ∀ i j, (g i (gen j) - gen j) - p (g i (gen j) - gen j) ∈ A)
    (x : V) (hx : x ∈ Submodule.span R
      {y : V | ∃ i : I, ∃ v ∈ Submodule.span R (Set.range gen), y = g i v - v}) :
    x - p x ∈ A := by
  let q : V →ₗ[R] V := LinearMap.id - p
  change x ∈ A.comap q
  refine (Submodule.span_le.mpr ?_) hx
  rintro y ⟨i, v, hv, rfl⟩
  let d : V →ₗ[R] V := g i - LinearMap.id
  change v ∈ (A.comap q).comap d
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨j, rfl⟩
  exact h i j

end Q473.CE74
