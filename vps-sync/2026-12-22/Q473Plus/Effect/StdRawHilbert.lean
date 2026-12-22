import Q473Plus.Effect.StdRawStable
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
variable {m : ℕ} (S : StandardChart m) (A : S.Raw)
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

def hilbertTail {r : ℕ} (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (d : ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ n ≥ d, finrank Ω ↥(I.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω n) +
    H n = chartCount r n

theorem hilbertTail_move {r : ℕ} (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (d : ℕ) (H : ℕ → ℕ) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (h : hilbertTail I d H) :
    hilbertTail (Ideal.map (framePull 1 f).toRingHom I) d H := by
  intro n hn
  rw [← framePull_hilbert f I n]
  exact h n hn

def hilbertPair (H G : ℕ → ℕ)
    (P : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω)) : Prop :=
  hilbertTail P S.d H ∧ hilbertTail Q S.e G

set_option maxHeartbeats 2000000 in
theorem hilbertStable (H G : ℕ → ℕ)
    (more : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω) → Prop)
    (move : ∀ P Q, S.rawGood A (S.hilbertPair H G) more P Q →
      ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
      more (Ideal.map (framePull 1 f).toRingHom P)
        (Ideal.map (framePull 1 (segreChange S.matrix.idx f)).toRingHom Q)) :
    ∀ P Q, S.rawGood A (S.hilbertPair H G) more P Q →
      ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
      S.rawGood A (S.hilbertPair H G) more (Ideal.map (framePull 1 f).toRingHom P)
        (Ideal.map (framePull 1 (segreChange S.matrix.idx f)).toRingHom Q) := by
  apply S.rawStable A
  intro P Q h f
  exact ⟨⟨hilbertTail_move P S.d H f h.1.2.2.1,
    hilbertTail_move Q S.e G _ h.1.2.2.2⟩,move P Q h f⟩
end Q473Plus.Effect.RankTables.StandardChart

