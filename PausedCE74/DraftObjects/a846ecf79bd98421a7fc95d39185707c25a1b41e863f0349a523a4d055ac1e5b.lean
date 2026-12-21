import Legendre473RefinedIsoCover

noncomputable section
namespace Q473.Legendre473

variable {L : Type} [Field L] [Algebra ℚ L]

theorem refinedPullbackUnique (d z : sumPairRing)
    (g h : refinedSecondRing d z →ₐ[ℚ] L)
    (he : ∀ a, g (refinedSecondMap d z (refinedFirstMap d a)) =
      h (refinedSecondMap d z (refinedFirstMap d a))) : g = h := by
  obtain ⟨e, he'⟩ := refinedIsoExists d z
  have eq : g.toRingHom.comp e.symm.toRingEquiv.toRingHom =
      h.toRingHom.comp e.symm.toRingEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (inverseRefinedDen d z))
    apply RingHom.ext
    intro a
    change g (e.symm (algebraMap sumPairRing
      (Localization.Away (inverseRefinedDen d z)) a)) =
      h (e.symm (algebraMap sumPairRing (Localization.Away (inverseRefinedDen d z)) a))
    rw [← he' a, e.symm_apply_apply]
    exact he a
  apply AlgHom.ext
  intro b
  have hb := DFunLike.congr_fun eq (e b)
  change g (e.symm (e b)) = h (e.symm (e b)) at hb
  simpa only [e.symm_apply_apply] using hb

theorem refinedPullbackCompatible (d z : sumPairRing)
    (p q : Chart false →ₐ[ℚ] L)
    (hc : refinedChartPairOn p q
      (fun a => refinedSecondMap d z (refinedFirstMap d a))) :
    ∃! g : refinedSecondRing d z →ₐ[ℚ] L,
      (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairLeft a))) = p a) ∧
      (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairRight a))) = q a) := by
  obtain ⟨g, hl, hr⟩ := hc
  refine ⟨g, ⟨hl, hr⟩, ?_⟩
  rintro h ⟨hl', hr'⟩
  apply refinedPullbackUnique d z
  have eq : (h.comp (refinedSecondMap d z)).comp (refinedFirstMap d) =
      (g.comp (refinedSecondMap d z)).comp (refinedFirstMap d) := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun a => (hl' a).trans (hl a).symm
    · exact AlgHom.ext fun a => (hr' a).trans (hr a).symm
  exact fun a => DFunLike.congr_fun eq a

theorem refinedInverseBranchesUnique (p q : Chart false →ₐ[ℚ] L)
    (hd : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away inversePairDX)))
    (hs : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away sumPairDen))) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃! g : refinedSecondRing d z →ₐ[ℚ] L,
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairLeft a))) = p a) ∧
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairRight a))) = q a) := by
  rcases ((refinedIsoFourChartCover p q).resolve_left hd).resolve_left hs with h | h
  · exact ⟨inversePairDelta, inversePairDX, Or.inl ⟨rfl, rfl⟩,
      refinedPullbackCompatible _ _ p q h⟩
  · exact ⟨inversePairCubic, sumPairDen, Or.inr ⟨rfl, rfl⟩,
      refinedPullbackCompatible _ _ p q h⟩

end Q473.Legendre473
