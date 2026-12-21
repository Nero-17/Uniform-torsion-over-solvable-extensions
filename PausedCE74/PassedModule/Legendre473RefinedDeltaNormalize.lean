import Legendre473RefinedSpecPoint

noncomputable section
namespace Q473.Legendre473

variable {L : Type} [Field L] [Algebra ℚ L]

private theorem mapDeltaPolynomial473 {A : Type} [CommRing A] [Algebra ℚ A]
    (f : A →ₐ[ℚ] L) (d z x y : A) :
    f (refinedPolynomial473 d z x y) =
      f d ^ 2 + (4 - f x - f y) * f z ^ 2 := by
  simp only [refinedPolynomial473, map_add, map_pow, map_mul, map_sub, map_ofNat]

theorem refinedDeltaNormalize
    (g : refinedSecondRing inversePairDelta inversePairDX →ₐ[ℚ] L)
    (hu : ∃! u : L, g (refinedSecondMap inversePairDelta inversePairDX
      (refinedFirstMap inversePairDelta inversePairDelta)) * u = 1)
    (hv : ∃! v : L, g (refinedSecondMap inversePairDelta inversePairDX
      (refinedNormalNum inversePairDelta inversePairDX)) * v = 1) :
    let f := (g.comp (refinedSecondMap inversePairDelta inversePairDX)).comp
      (refinedFirstMap inversePairDelta)
    ∃ u v : L, f inversePairDelta * u = 1 ∧
      (1 + (4 - f (sumPairLeft (x false)) - f (sumPairRight (x false))) *
        (f inversePairDX * u)^2) * v = 1 ∧
      f (refinedSecondFactor inversePairDelta inversePairDX) * (v * u^2) = 1 := by
  let j := g.comp (refinedSecondMap inversePairDelta inversePairDX)
  let f := j.comp (refinedFirstMap inversePairDelta)
  let u := j (IsLocalization.Away.invSelf (S := refinedFirstRing inversePairDelta)
    inversePairDelta)
  have h : f inversePairDelta * u = 1 := by
    have ht : refinedFirstMap inversePairDelta inversePairDelta *
        IsLocalization.Away.invSelf (S := refinedFirstRing inversePairDelta)
          inversePairDelta = 1 :=
      IsLocalization.Away.mul_invSelf (S := refinedFirstRing inversePairDelta) inversePairDelta
    exact (map_mul j _ _).symm.trans ((congrArg j ht).trans (map_one j))
  obtain ⟨w, hw, hwuniq⟩ := hu
  obtain ⟨v, hV, _⟩ := hv
  change j (refinedNormalNum inversePairDelta inversePairDX) * v = 1 at hV
  unfold refinedNormalNum refinedNumGeneric473 at hV
  rw [map_mul j, map_pow j] at hV
  change f (refinedSecondFactor inversePairDelta inversePairDX) * u^2 * v = 1 at hV
  have he : u = w := hwuniq u h
  refine ⟨w, v, hw, ?_, ?_⟩
  · rw [← he]
    change (1 + (4 - f (sumPairLeft (x false)) - f (sumPairRight (x false))) *
      (f inversePairDX * u)^2) * v = 1
    unfold refinedSecondFactor at hV
    have hp := mapDeltaPolynomial473 (A := sumPairRing) (L := L) f
      inversePairDelta inversePairDX (sumPairLeft (x false)) (sumPairRight (x false))
    calc
      _ = ((f inversePairDelta * u)^2 +
        (4 - f (sumPairLeft (x false)) - f (sumPairRight (x false))) *
          (f inversePairDX * u)^2) * v := by rw [h, one_pow]
      _ = (f inversePairDelta ^ 2 +
        (4 - f (sumPairLeft (x false)) - f (sumPairRight (x false))) *
          f inversePairDX ^ 2) * u ^ 2 * v := by ring
      _ = 1 := (congrArg (fun a : L => a * u ^ 2 * v) hp).symm.trans hV
  · rw [← he, mul_comm v, ← mul_assoc]
    exact hV

end Q473.Legendre473
