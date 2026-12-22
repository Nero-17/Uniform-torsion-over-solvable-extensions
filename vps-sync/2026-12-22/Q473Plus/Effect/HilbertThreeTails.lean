import Q473Plus.Effect.HilbertFunctions
import Q473Plus.Effect.StdRawHilbert
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Payload Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
noncomputable def pieceDimension {r : ℕ} (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (t : ℕ) :=
  finrank Ω ↥(P.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω t)
theorem hilbert_three_tails (m T : ℕ)
    (P D : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω))
    (G : Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω))
    (χ : ℤ → ℤ)
    (rr : ∀ s : ℤ, 0 < s → 0 ≤ χ s ∧ (χ s)^2 = s^(2*(4*m)))
    (seq : ∀ t ≥ T, ∃ a d g : ℕ,
      pieceDimension P t + a = chartCount (embeddingRank m) t ∧
      pieceDimension D t + d = chartCount (embeddingRank m) t ∧
      pieceDimension G t + g = chartCount (graphWidth m) t ∧
      (a : ℤ) = χ (2*level m*t) ∧
      (a : ℤ) = χ (2*level m*t-1) + d ∧
      (g : ℤ)^2 = (graphPolarMatrix (2*level m*t)).det^(2*(4*m))) :
    hilbertTail P (max T 1) (hilbertX m) ∧ hilbertTail D (max T 1) (hilbertD m) ∧
      hilbertTail G (max T 1) (hilbertG m) := by
  have all (t : ℕ) (ht : max T 1 ≤ t) :
      pieceDimension P t + hilbertX m t = chartCount (embeddingRank m) t ∧
      pieceDimension D t + hilbertD m t = chartCount (embeddingRank m) t ∧
      pieceDimension G t + hilbertG m t = chartCount (graphWidth m) t := by
    obtain ⟨a,d,g,hp,hd,hg,ha,hs,hdeg⟩ := seq t (max_le_iff.mp ht).1
    obtain ⟨rfl,rfl,rfl⟩ := hilbert_functions m t (max_le_iff.mp ht).2 χ a d g rr ha hs hdeg
    exact ⟨hp,hd,hg⟩
  exact ⟨fun t ht => (all t ht).1,fun t ht => (all t ht).2.1,fun t ht => (all t ht).2.2⟩
end Q473Plus.Effect.RankTables.StandardChart
