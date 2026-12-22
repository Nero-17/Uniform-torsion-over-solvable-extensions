import Q473Plus.Effect.HilbertChartBasis

namespace Q473Plus.Effect.Atlas.Query
open Module
variable {Ω : Type} [Field Ω] {a : ℕ}

theorem dimension_pick_iff (D : Submodule Ω (Fin a → Ω)) (q : ℕ) :
    (∃ pick : Fin q → Fin a,
      LinearIndependent Ω (fun j => D.mkQ (Pi.single (pick j) 1))) ↔
    q ≤ finrank Ω ((Fin a → Ω) ⧸ D) := by
  constructor
  · rintro ⟨pick, li⟩
    simpa using li.fintype_card_le_finrank
  · intro h
    obtain ⟨pick, B, _, _, basis, _, _⟩ :=
      hilbert_chart_basis D.mkQ D.mkQ_surjective rfl
    refine ⟨pick ∘ Fin.castLEEmb h, ?_⟩
    have li := B.linearIndependent.comp (Fin.castLEEmb h) (Fin.castLEEmb h).injective
    simpa only [Function.comp_def, basis] using li

theorem dimension_criterion (D : Submodule Ω (Fin a → Ω)) (q : ℕ) :
    finrank Ω ((Fin a → Ω) ⧸ D) = q ↔
      (∃ pick : Fin q → Fin a,
        LinearIndependent Ω (fun j => D.mkQ (Pi.single (pick j) 1))) ∧
      ¬ ∃ pick : Fin (q + 1) → Fin a,
        LinearIndependent Ω (fun j => D.mkQ (Pi.single (pick j) 1)) := by
  rw [dimension_pick_iff D q, dimension_pick_iff D (q + 1)]
  omega

end Q473Plus.Effect.Atlas.Query

