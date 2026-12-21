import Legendre473ActualDeltaSolution

noncomputable section
namespace Q473.Legendre473
variable {L : Type} [Field L] [Algebra ℚ L]

private theorem inverseValue473 (a x : L) (h : a * x = 1) : x = a⁻¹ := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  calc
    x = (a⁻¹ * a) * x := by rw [inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ := by rw [mul_assoc, h, mul_one]

theorem deltaInverseValue473
    (g : refinedSecondRing inversePairDelta inversePairDX →ₐ[ℚ] L) :
    let f := (g.comp (refinedSecondMap inversePairDelta inversePairDX)).comp
      (refinedFirstMap inversePairDelta)
    f (refinedSecondFactor inversePairDelta inversePairDX) ≠ 0 ∧
    (f (refinedSecondFactor inversePairDelta inversePairDX))⁻¹ =
      (1 + (4 - f (sumPairLeft (x false)) - f (sumPairRight (x false))) *
        (f inversePairDX * (f inversePairDelta)⁻¹)^2)⁻¹ * ((f inversePairDelta)⁻¹)^2 := by
  obtain ⟨u, v, hu, hv, hd⟩ := actualDeltaSolution473 g
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz, zero_mul] at hd
    exact zero_ne_one hd
  · have eu := inverseValue473 _ _ hu
    have ev := inverseValue473 _ _ hv
    have ed := inverseValue473 _ _ hd
    rw [ev, eu] at ed
    exact ed.symm

end Q473.Legendre473
