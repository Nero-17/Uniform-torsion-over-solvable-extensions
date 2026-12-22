import Mathlib

namespace Q473Plus.Effect.Degree

variable {K ι : Type} [Field K] [Finite ι] (A : Subring K) (v : ι → K)

theorem line_fg : (Submodule.span A (Set.range v)).FG :=
  Submodule.fg_span (Set.finite_range v)

theorem line_finrank [IsFractionRing A K] (hv : ∃ i, v i ≠ 0) :
    Module.finrank A (Submodule.span A (Set.range v)) = 1 := by
  obtain ⟨i, hi⟩ := hv
  letI := Submodule.IsLattice.of_fg K (line_fg A v)
  have full : Submodule.span K (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    have hx := (Submodule.span K (Set.range v)).smul_mem (x / v i)
      (Submodule.subset_span (show v i ∈ Set.range v from ⟨i, rfl⟩))
    simpa only [smul_eq_mul, div_mul_cancel₀ x hi] using hx
  rw [← Submodule.IsLattice.finrank_span_eq_finrank K (Submodule.span A (Set.range v)),
    Submodule.span_span_of_tower, full]
  simp

end Q473Plus.Effect.Degree

