import Mathlib.LinearAlgebra.Projectivization.Basic

namespace Q473Plus.Effect

variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem hilbertConeMark (e : V ≃ₗ[K] W) (x : I → V) (y : I → W)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (lines : ∀ i, (Submodule.span K {x i}).map e.toLinearMap =
      Submodule.span K {y i}) (i : I) :
    Projectivization.map e.toLinearMap e.injective (Projectivization.mk K (x i) (hx i)) =
      Projectivization.mk K (y i) (hy i) := by
  rw [Projectivization.map_mk]
  apply Projectivization.submodule_injective
  have h := lines i
  rw [Submodule.map_span, Set.image_singleton] at h
  exact h

end Q473Plus.Effect
