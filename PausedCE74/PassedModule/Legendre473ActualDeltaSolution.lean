import Legendre473RefinedDeltaNormalize

noncomputable section
namespace Q473.Legendre473
variable {L : Type} [Field L] [Algebra ℚ L]

private theorem actualInverseUnique473 (a b : L) (h : a * b = 1) :
    ∀ c : L, a * c = 1 → c = b := by
  intro c hc
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (hc.trans h.symm)

theorem actualDeltaSolution473
    (g : refinedSecondRing inversePairDelta inversePairDX →ₐ[ℚ] L)
    :
    let f := (g.comp (refinedSecondMap inversePairDelta inversePairDX)).comp
      (refinedFirstMap inversePairDelta)
    ∃ u v : L, f inversePairDelta * u = 1 ∧
      (1 + (4 - f (sumPairLeft (x false)) - f (sumPairRight (x false))) *
        (f inversePairDX * u)^2) * v = 1 ∧
      f (refinedSecondFactor inversePairDelta inversePairDX) * (v * u^2) = 1 := by
  let d := inversePairDelta
  let z := inversePairDX
  apply refinedDeltaNormalize g
  · have h : refinedFirstMap d d *
        IsLocalization.Away.invSelf (S := refinedFirstRing d) d = 1 :=
      IsLocalization.Away.mul_invSelf (S := refinedFirstRing d) d
    have hv := congrArg g (congrArg (refinedSecondMap d z) h)
    simp only [map_mul, map_one] at hv
    exact ⟨_, hv, actualInverseUnique473 _ _ hv⟩
  · have h : refinedSecondMap d z (refinedNormalNum d z) *
        IsLocalization.Away.invSelf (S := refinedSecondRing d z)
          (refinedNormalNum d z) = 1 :=
      IsLocalization.Away.mul_invSelf (S := refinedSecondRing d z) (refinedNormalNum d z)
    have hv := congrArg g h
    simp only [map_mul, map_one] at hv
    exact ⟨_, hv, actualInverseUnique473 _ _ hv⟩

end Q473.Legendre473
