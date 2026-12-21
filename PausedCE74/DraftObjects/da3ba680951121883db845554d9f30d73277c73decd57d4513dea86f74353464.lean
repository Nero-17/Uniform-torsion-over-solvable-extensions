import Legendre473RefinedIso

noncomputable section
namespace Q473.Legendre473

variable {L : Type} [Field L] [Algebra ℚ L]

def refinedChartPairOn {T : Type} [CommRing T] [Algebra ℚ T]
    (p q : Chart false →ₐ[ℚ] L) (ι : sumPairRing → T) : Prop :=
  ∃ g : T →ₐ[ℚ] L, (∀ a, g (ι (sumPairLeft a)) = p a) ∧
    (∀ a, g (ι (sumPairRight a)) = q a)

private theorem refinedChartPairTransport (p q : Chart false →ₐ[ℚ] L)
    (d z : sumPairRing)
    (h : refinedChartPairOn p q
      (algebraMap sumPairRing (Localization.Away (inverseRefinedDen d z)))) :
    refinedChartPairOn p q (fun a => refinedSecondMap d z (refinedFirstMap d a)) := by
  obtain ⟨g, hl, hr⟩ := h
  obtain ⟨e, he⟩ := refinedIsoExists d z
  refine ⟨g.comp e.toAlgHom, ?_, ?_⟩
  · intro a
    exact (congrArg g (he (sumPairLeft a))).trans (hl a)
  · intro a
    exact (congrArg g (he (sumPairRight a))).trans (hr a)

theorem refinedIsoFourChartCover (p q : Chart false →ₐ[ℚ] L) :
    refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away inversePairDX)) ∨
    refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away sumPairDen)) ∨
    refinedChartPairOn p q (fun a => refinedSecondMap inversePairDelta inversePairDX
      (refinedFirstMap inversePairDelta a)) ∨
    refinedChartPairOn p q (fun a => refinedSecondMap inversePairCubic sumPairDen
      (refinedFirstMap inversePairCubic a)) := by
  obtain ⟨⟨i, j⟩, g, hl, hr⟩ := refined_pair_chart_lift p q
  cases i <;> cases j
  · exact Or.inl ⟨g, hl, hr⟩
  · exact Or.inr (Or.inl ⟨g, hl, hr⟩)
  · exact Or.inr (Or.inr (Or.inl
      (refinedChartPairTransport p q inversePairDelta inversePairDX ⟨g, hl, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr
      (refinedChartPairTransport p q inversePairCubic sumPairDen ⟨g, hl, hr⟩)))

end Q473.Legendre473
