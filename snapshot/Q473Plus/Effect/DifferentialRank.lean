import Q473Plus.Effect.Differentials
import Q473Plus.Effect.ImageRing
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem differential_rank_of_trdeg {K F : Type} [Field K] [Field F] [CharZero K]
    [Algebra K F] {n : ℕ} (h : Algebra.trdeg K F = n) :
    n = Module.finrank F (KaehlerDifferential K F) := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K F
  have card : Cardinal.mk (Fin n) = Cardinal.mk B := by
    rw [hB.cardinalMk_eq_trdeg, h]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp card
  obtain ⟨b, _⟩ := Atlas.differential_basis (hB.comp_equiv e)
  simpa using (Module.finrank_eq_card_basis b).symm
end
end Q473Plus.Effect.Payload
