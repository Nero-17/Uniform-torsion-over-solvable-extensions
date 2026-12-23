import Mathlib

namespace Q473.TraceExtend17641
open scoped TensorProduct

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type*) [Field L] [Algebra K L]

theorem actual_adjoin (E : Subalgebra K (Module.End K V))
    (e : Module.Basis I K E) :
    (Algebra.adjoin L (Set.range fun a : E => (a : Module.End K V).baseChange L)).toSubmodule =
      Submodule.span L (Set.range fun i => (e i : Module.End K V).baseChange L) := by
  let F : E →ₗ[K] Module.End L (L ⊗[K] V) :=
    (LinearMap.baseChangeHom K L V V).comp E.val.toLinearMap
  let M : Submonoid (Module.End L (L ⊗[K] V)) :=
    { carrier := Set.range F
      one_mem' := by
        refine ⟨1, ?_⟩
        change (1 : Module.End K V).baseChange L = 1
        rw [LinearMap.baseChange_one]
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a * b, ?_⟩
        exact LinearMap.baseChange_mul (A := L) (a : Module.End K V) (b : Module.End K V) }
  let S := Submodule.span L (Set.range fun i => F (e i))
  have hgen : ∀ a : E, F a ∈ S := by
    have hle : Submodule.span K (Set.range e) ≤
        (S.restrictScalars K).comap F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change F (e i) ∈ S
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [e.span_eq] at hle
    intro a
    exact hle (Submodule.mem_top : a ∈ (⊤ : Submodule K E))
  change (Algebra.adjoin L (M : Set (Module.End L (L ⊗[K] V)))).toSubmodule = S
  rw [Algebra.adjoin_eq_span, M.closure_eq]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hgen a
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (show F (e i) ∈ M from ⟨e i, rfl⟩)

end Q473.TraceExtend17641
