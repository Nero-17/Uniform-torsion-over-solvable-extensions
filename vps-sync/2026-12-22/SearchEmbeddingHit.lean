import SearchEmbeddingComplete

namespace Q473Plus.Effect.FiniteProof
open Polynomial

theorem absoluteEmbedding_hit (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] (σ : K →ₐ[ℚ] L) :
    ∃ i j : ℕ, absoluteAccept i = true ∧ absoluteAccept j = true ∧
      ∃ (eK : AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] K)
        (eL : AdjoinRoot (absoluteRational j) ≃ₐ[ℚ] L)
        (y : AdjoinRoot (absoluteRational j)),
        aeval y (absoluteRational i) = 0 ∧
        (∃! f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j),
          f (AdjoinRoot.root (absoluteRational i)) = y) ∧
        ∀ f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j),
          f (AdjoinRoot.root (absoluteRational i)) = y →
          ∀ x, eL (f x) = σ (eK x) := by
  obtain ⟨i, hi, ⟨eK⟩⟩ := absoluteNumberField_hit K
  obtain ⟨j, hj, ⟨eL⟩⟩ := absoluteNumberField_hit L
  exact ⟨i, j, hi, hj, eK, eL, absoluteEmbedding_complete i j eK eL σ⟩

#print axioms absoluteEmbedding_hit
end Q473Plus.Effect.FiniteProof
