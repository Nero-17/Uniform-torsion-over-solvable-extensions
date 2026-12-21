import Q473HilbertQuotientChainBound
import CommonChartRank
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory AlgebraicGeometry
attribute [local instance] specializationOrder

theorem hilbertAtlasQuotientChains473 {K : Type} [Field K] {Y : Scheme.{0}}
    (V : Y.OpenCover.{0}) {d : ℕ} (m : V.I₀ → ℕ) (small : ∀ i, m i ≤ d)
    (I : ∀ i, Ideal (MvPolynomial (Fin (m i)) K))
    (e : ∀ i, V.X i ≅ Spec (CommRingCat.of (MvPolynomial (Fin (m i)) K ⧸ I i))) :
    ∀ i, topologicalKrullDim (V.X i) ≤ d ∧
      ∀ (n : ℕ) (c : Fin (n + 1) → Spec (CommRingCat.of
        (MvPolynomial (Fin (m i)) K ⧸ I i))), StrictMono c → n ≤ d := by
  intro i
  have bound : topologicalKrullDim (V.X i) ≤ d := by
    refine (IsHomeomorph.topologicalKrullDim_eq _ (e i).hom.homeomorph.isHomeomorph).le.trans ?_
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin (m i)) K ⧸ I i)) ≤ _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    refine (ringKrullDim_le_of_surjective (Ideal.Quotient.mk (I i))
      Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
    have hn : Nat.card (Fin (m i)) ≤ d := by simpa using small i
    have he : (Nat.card (Fin (m i)) : ℕ∞) ≤ (d : ℕ∞) := ENat.coe_le_coe.mpr hn
    exact WithBot.coe_le_coe.mpr he
  exact ⟨bound, fun _ c hc => hilbertQuotientChainBound473 (I i) (e i) bound c hc⟩

#print axioms hilbertAtlasQuotientChains473
end Q473Plus.Effect.Payload
