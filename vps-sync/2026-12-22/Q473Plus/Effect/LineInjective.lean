import Mathlib

namespace Q473Plus.Effect.Degree

theorem line_injective {K ι V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Subring K) (v : ι → K) (w : V) (hw : w ≠ 0) :
    ∃ f : (Submodule.span A (Set.range v)) →ₗ[A] V,
      Function.Injective f ∧ (∀ x, f x = x.val • w) ∧
      LinearMap.range f = Submodule.span A (Set.range fun i => v i • w) := by
  let g : K →ₗ[A] V :=
    { toFun := fun x => x • w
      map_add' := fun x y => add_smul x y w
      map_smul' := fun a x => smul_assoc a x w }
  let M := Submodule.span A (Set.range v)
  refine ⟨g.comp M.subtype, ?_, fun x => rfl, ?_⟩
  · intro x y h
    change x.val • w = y.val • w at h
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp ((sub_smul x.val y.val w).trans (sub_eq_zero.mpr h))).resolve_right hw
  · rw [LinearMap.range_comp, Submodule.range_subtype]
    unfold M
    rw [Submodule.map_span, ← Set.range_comp] <;> rfl

end Q473Plus.Effect.Degree

