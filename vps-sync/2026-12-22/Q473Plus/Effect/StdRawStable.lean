import Q473Plus.Effect.StdRawModel
import Q473Plus.Effect.StdCutMove
import Q473Plus.Effect.StdNondegenerateMove
import Q473Plus.Effect.StdSegreMove
import Q473Plus.Effect.StdBoundMove
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m) (A : S.Raw)
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

set_option maxHeartbeats 1600000 in
theorem rawStable (hilb more : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω) → Prop)
    (move : ∀ P Q, S.rawGood A hilb more P Q →
      ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
      let P' := Ideal.map (framePull 1 f).toRingHom P
      let Q' := Ideal.map (framePull 1 (segreChange S.matrix.idx f)).toRingHom Q
      hilb P' Q' ∧ more P' Q') :
    ∀ P Q, S.rawGood A hilb more P Q →
      ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
      S.rawGood A hilb more (Ideal.map (framePull 1 f).toRingHom P)
        (Ideal.map (framePull 1 (segreChange S.matrix.idx f)).toRingHom Q) := by
  intro P Q h f
  obtain ⟨a,b⟩ := move P Q h f
  exact ⟨⟨cut_move P f h.1.1,cut_move Q _ h.1.2.1,a⟩,
    std_segre_move S.matrix.idx Q f h.2.1,nondegenerate_move P f h.2.2.1,
    gradientBound_move P f h.2.2.2.1,gradientBound_move Q _ h.2.2.2.2.1,b⟩
end Q473Plus.Effect.RankTables.StandardChart

