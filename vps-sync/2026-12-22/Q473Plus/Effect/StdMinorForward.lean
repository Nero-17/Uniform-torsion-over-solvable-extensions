import Mathlib

namespace Q473Plus.Effect.Atlas.Query

theorem minor_rank_le {Ω : Type} [Field Ω] {t r m : ℕ}
    (v : Fin t → Fin 1 × Fin r → Ω) (rows : Fin m → Fin t) (cols : Fin m → Fin r)
    (h : (Matrix.of fun i j => v (rows i) (0,cols j)).det ≠ 0) :
    m ≤ Module.finrank Ω (Submodule.span Ω (Set.range v)) := by
  let W := Submodule.span Ω (Set.range v)
  let u : Fin m → W := fun i => ⟨v (rows i), Submodule.subset_span ⟨rows i,rfl⟩⟩
  let restrict : W →ₗ[Ω] (Fin m → Ω) :=
    { toFun := fun x j => x.val (0,cols j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ht : (Matrix.of fun i j => v (rows i) (0,cols j)).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact h
  have li : LinearIndependent Ω (restrict ∘ u) :=
    Matrix.linearIndependent_cols_of_det_ne_zero ht
  have hu : LinearIndependent Ω u := LinearIndependent.of_comp restrict li
  simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank

end Q473Plus.Effect.Atlas.Query

