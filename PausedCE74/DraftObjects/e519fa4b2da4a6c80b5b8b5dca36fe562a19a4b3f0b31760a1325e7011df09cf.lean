import Legendre473RefinedPullback

noncomputable section
namespace Q473.Legendre473
variable {L : Type} [Field L] [Algebra ℚ L]

private theorem decodeInverseUnique473 (a b : L) (h : a * b = 1) :
    ∀ c : L, a * c = 1 → c = b := by
  intro c hc
  calc
    c = c * (a * b) := by rw [h, mul_one]
    _ = (a * c) * b := by rw [← mul_assoc, mul_comm c a]
    _ = b := by rw [hc, one_mul]

theorem refinedDecodeUnits (p q : Chart false →ₐ[ℚ] L)
    (hd : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away inversePairDX)))
    (hs : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away sumPairDen))) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃! g : refinedSecondRing d z →ₐ[ℚ] L,
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairLeft a))) = p a) ∧
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairRight a))) = q a) ∧
        (∃! u : L, g (refinedSecondMap d z (refinedFirstMap d d)) * u = 1) ∧
        (∃! v : L, g (refinedSecondMap d z (refinedNormalNum d z)) * v = 1) := by
  obtain ⟨d, z, hdz, g, ⟨hl, hr⟩, huniq⟩ := refinedInverseBranchesUnique p q hd hs
  refine ⟨d, z, hdz, g, ⟨hl, hr, ?_, ?_⟩, fun h hh => huniq h ⟨hh.1, hh.2.1⟩⟩
  · have h : refinedFirstMap d d *
        IsLocalization.Away.invSelf (S := refinedFirstRing d) d = 1 :=
      IsLocalization.Away.mul_invSelf (S := refinedFirstRing d) d
    have hv := congrArg g (congrArg (refinedSecondMap d z) h)
    simp only [map_mul, map_one] at hv
    exact ⟨_, hv, decodeInverseUnique473 _ _ hv⟩
  · have h : refinedSecondMap d z (refinedNormalNum d z) *
        IsLocalization.Away.invSelf (S := refinedSecondRing d z)
          (refinedNormalNum d z) = 1 :=
      IsLocalization.Away.mul_invSelf (S := refinedSecondRing d z) (refinedNormalNum d z)
    have hv := congrArg g h
    simp only [map_mul, map_one] at hv
    exact ⟨_, hv, decodeInverseUnique473 _ _ hv⟩

end Q473.Legendre473
