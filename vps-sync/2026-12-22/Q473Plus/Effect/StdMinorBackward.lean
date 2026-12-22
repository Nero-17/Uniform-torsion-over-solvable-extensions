import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open Module Matrix

private theorem select_independent_minor {Ω V I : Type} [Field Ω] [AddCommGroup V]
    [Module Ω V] [Fintype I] {m : ℕ} (v : I → V)
    (h : m ≤ finrank Ω (Submodule.span Ω (Set.range v))) :
    ∃ rows : Fin m → I, LinearIndependent Ω (v ∘ rows) := by
  classical
  obtain ⟨s, sub, span, li⟩ := exists_linearIndependent Ω (Set.range v)
  letI : Fintype s := (Set.finite_range v).subset sub |>.fintype
  have card : m ≤ Fintype.card s := by
    rw [← finrank_span_eq_card li, Subtype.range_coe, span]
    exact h
  let e := (Fin.castLEEmb card).trans (Fintype.equivFin s).symm.toEmbedding
  choose rows eq using fun i => sub (e i).property
  refine ⟨rows, ?_⟩
  rw [show v ∘ rows = ((↑) : s → V) ∘ e from funext eq]
  exact li.comp e e.injective

theorem rank_le_minor {Ω : Type} [Field Ω] {t r m : ℕ} (v : Fin t → Fin 1 × Fin r → Ω)
    (h : m ≤ Module.finrank Ω (Submodule.span Ω (Set.range v))) :
    ∃ (rows : Fin m → Fin t) (cols : Fin m → Fin r),
      (Matrix.of fun i j => v (rows i) (0, cols j)).det ≠ 0 := by
  obtain ⟨rows, li⟩ := select_independent_minor v h
  let A : Matrix (Fin m) (Fin 1 × Fin r) Ω := Matrix.of (v ∘ rows)
  have dim : m ≤ finrank Ω (Submodule.span Ω (Set.range A.col)) := by
    rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_transpose,
      Matrix.rank_eq_finrank_span_cols]
    change m ≤ finrank Ω (Submodule.span Ω (Set.range (v ∘ rows)))
    rw [finrank_span_eq_card li, Fintype.card_fin]
  obtain ⟨cols, hc⟩ := select_independent_minor A.col dim
  refine ⟨rows, fun j => (cols j).2, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col ?_)⟩
  have eq : (fun j i => v (rows i) (0, (cols j).2)) = A.col ∘ cols := by
    funext j i
    rw [← show (cols j).1 = 0 from Subsingleton.elim _ _]
    rfl
  change LinearIndependent Ω (fun j i => v (rows i) (0, (cols j).2))
  rw [eq]
  exact hc

end Q473Plus.Effect.Atlas.Query

