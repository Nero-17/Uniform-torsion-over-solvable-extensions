import Mathlib

namespace Q473.RestrictLieCoords2225
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem cyclic_coordinates
    (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
    (N : ℕ) (v : V) (hv : v ≠ 0)
    (hkill : ∀ x ∈ derivedSeries K L N, ⁅x, v⁆ = 0)
    {D : Type*} [Fintype D] [DecidableEq D]
    (b : Module.Basis D K ↥(LieSubmodule.lieSpan K L ({v} : Set V))) :
    ∃ (ρ : L →ₗ⁅K⁆ Matrix D D K)
      (u : ↥(LieSubmodule.lieSpan K L ({v} : Set V))),
      u.val = v ∧
      (∀ x : L, ∀ w, (ρ x).mulVec (b.equivFun w) = b.equivFun ⁅x, w⁆) ∧
      b.equivFun u ≠ 0 ∧
      ∀ x ∈ derivedSeries K L N, (ρ x).mulVec (b.equivFun u) = 0 := by
  let C := LieSubmodule.lieSpan K L ({v} : Set V)
  have hvC : v ∈ C := by
    apply LieSubmodule.subset_lieSpan
    exact Set.mem_singleton v
  let u : C := ⟨v, hvC⟩
  let A := LieModule.toEnd K L C
  let E := LinearMap.toMatrixAlgEquiv b
  let ρ : L →ₗ⁅K⁆ Matrix D D K :=
    { toLinearMap := E.toLinearMap.comp A.toLinearMap
      map_lie' := by
        intro x y
        change E (A ⁅x, y⁆) = ⁅E (A x), E (A y)⁆
        rw [A.map_lie]
        change E (A x * A y - A y * A x) = E (A x) * E (A y) - E (A y) * E (A x)
        rw [map_sub, map_mul, map_mul] }
  have action (x : L) (w : C) :
      (ρ x).mulVec (b.equivFun w) = b.equivFun ⁅x, w⁆ := by
    exact LinearMap.toMatrix_mulVec_repr b b (A x) w
  refine ⟨ρ, u, rfl, action, ?_, ?_⟩
  · intro h
    have hu : u = 0 := b.equivFun.injective (h.trans (map_zero b.equivFun).symm)
    exact hv (congrArg Subtype.val hu)
  · intro x hx
    have hu : ⁅x, u⁆ = 0 := Subtype.ext (hkill x hx)
    rw [action, hu, map_zero]

end Q473.RestrictLieCoords2225
