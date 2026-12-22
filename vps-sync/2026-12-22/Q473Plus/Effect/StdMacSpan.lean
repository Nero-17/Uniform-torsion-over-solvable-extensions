import Q473Plus.Effect.StdMacRow

namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module

noncomputable def timesVariables {Ω : Type} [Field Ω] {r : ℕ}
    (W : Submodule Ω (MvPolynomial (Fin 1 × Fin r) Ω)) :
    Submodule Ω (MvPolynomial (Fin 1 × Fin r) Ω) :=
  Submodule.span Ω {f | ∃ j : Fin r, ∃ g ∈ W, f = X (0,j) * g}

theorem macProducts_span {Ω : Type} [Field Ω] (r d : ℕ)
    (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω) :
    Submodule.span Ω (Set.range (macProducts r d v)) =
      timesVariables (Submodule.span Ω (Set.range (macRelation r d v))) := by
  unfold timesVariables
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let a := (finProdFinEquiv.symm i : Fin (chartCount r d) × Fin r)
    exact Submodule.subset_span ⟨a.2,macRelation r d v a.1,
      Submodule.subset_span (Set.mem_range_self a.1),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,g,hg,rfl⟩
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨i,rfl⟩ := h
      apply Submodule.subset_span
      exact ⟨finProdFinEquiv (i,j),by simp [macProducts]⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ha

end Q473Plus.Effect.RankTables.StandardChart



