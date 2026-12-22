import Q473Plus.Effect.ExtractRatios

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

variable {k I : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    [Algebra k X.functionField] {n : I → ℕ}

theorem global_ratio_field (M : X.Modules) (s : Γ(M, ⊤))
    (x : ∀ i, Fin (n i) → X.functionField) (w : ∀ i, Fin (n i) → Γ(M, ⊤))
    (hw : ∀ i j, M.presheaf.germ ⊤ (genericPoint X) trivial (w i j) =
      x i j • M.presheaf.germ ⊤ (genericPoint X) trivial s)
    (h : Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) X.functionField) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k (sectionRatios M s)) X.functionField := by
  have sub : (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2) ⊆ sectionRatios M s := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨w i j, hw i j⟩
  have h' := IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mpr
  constructor
  intro z
  exact IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono sub) (h'.isAlgebraic z)

end Q473Plus.Effect.Degree

