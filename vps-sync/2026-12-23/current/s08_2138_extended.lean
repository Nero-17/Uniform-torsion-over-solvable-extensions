import Mathlib

namespace Q473.Extended2138

variable {R O M : Type*} [CommRing R] [CommRing O] [AddCommGroup M]
    [Module R M] [Module O M]

variable (B : M →ₗ[O] M →ₗ[O] M)

noncomputable def step (L : Submodule R M) : Submodule R M :=
  Submodule.span R {z | ∃ x ∈ L, ∃ y ∈ L, B x y = z}

theorem extend_step (L : Submodule R M) (x y : M)
    (hx : x ∈ Submodule.span O (L : Set M))
    (hy : y ∈ Submodule.span O (L : Set M)) :
    B x y ∈ Submodule.span O (step B L : Set M) := by
  let K := Submodule.span O (step B L : Set M)
  change B x y ∈ K
  refine Submodule.span_induction (p := fun u _ => B u y ∈ K) ?_ ?_ ?_ ?_ hx
  · intro u hu
    refine Submodule.span_induction (p := fun v _ => B u v ∈ K) ?_ ?_ ?_ ?_ hy
    · intro v hv
      apply Submodule.subset_span
      change B u v ∈ step B L
      exact Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
    · rw [map_zero]
      exact K.zero_mem
    · intro v w _ _ hv hw
      rw [map_add]
      exact K.add_mem hv hw
    · intro a v _ hv
      rw [map_smul]
      exact K.smul_mem a hv
  · rw [map_zero, LinearMap.zero_apply]
    exact K.zero_mem
  · intro u v _ _ hu hv
    rw [map_add, LinearMap.add_apply]
    exact K.add_mem hu hv
  · intro a u _ hu
    rw [map_smul, LinearMap.smul_apply]
    exact K.smul_mem a hu

noncomputable def layer (L : Submodule R M) : ℕ → Submodule R M
  | 0 => L
  | n + 1 => step B (layer L n)

theorem closed (L : Submodule R M) (n : ℕ) (x y : M)
    (hx : x ∈ Submodule.span O (layer B L n : Set M))
    (hy : y ∈ Submodule.span O (layer B L n : Set M)) :
    B x y ∈ Submodule.span O (layer B L (n + 1) : Set M) := by
  rw [layer]
  exact extend_step B (layer B L n) x y hx hy

end Q473.Extended2138
