import Mathlib

open TensorProduct

namespace Q473.Twist879

theorem local_span {R F I : Type*} [CommRing R] [AddCommGroup F] [Module R F]
    (M : Submodule R F) (t : I → F) (h : Submodule.span R (Set.range t) = M)
    (A : Type*) [CommRing A] [Algebra R A] :
    ∃ t₀ : I → M, (∀ i, (t₀ i : F) = t i) ∧
      Submodule.span R (Set.range t₀) = ⊤ ∧
      Submodule.span A (Set.range fun i => (1 : A) ⊗ₜ[R] t₀ i) = ⊤ := by
  have ht (i : I) : t i ∈ M := by
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self i)
  let t₀ : I → M := fun i => ⟨t i, ht i⟩
  have hs : Submodule.span R (Set.range t₀) = ⊤ := by
    apply Submodule.map_injective_of_injective M.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    exact h
  refine ⟨t₀, fun _ => rfl, hs, ?_⟩
  have hb := congrArg (fun N : Submodule R M => N.baseChange A) hs
  change (Submodule.span R (Set.range t₀)).baseChange A =
    (⊤ : Submodule R M).baseChange A at hb
  rw [Submodule.baseChange_span, ← Set.range_comp, Submodule.baseChange_top] at hb
  exact hb

end Q473.Twist879
