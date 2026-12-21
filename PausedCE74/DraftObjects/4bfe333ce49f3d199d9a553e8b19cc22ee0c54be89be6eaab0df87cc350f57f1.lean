import Legendre473RefinedSpecEval

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {L : Type} [Field L] [Algebra ℚ L]

private theorem pairedInverse473 (a b : L) (ha : ∃! x : L, a*x = 1)
    (hb : ∃! y : L, b*y = 1) : ∃! w : L, (a*b)*w = 1 := by
  obtain ⟨x, hx, _⟩ := ha
  obtain ⟨y, hy, _⟩ := hb
  have he : (a*b)*(x*y) = 1 := by rw [mul_mul_mul_comm, hx, hy, one_mul]
  refine ⟨x*y, he, ?_⟩
  intro w hw
  calc
    w = w*((a*b)*(x*y)) := by rw [he, mul_one]
    _ = ((a*b)*w)*(x*y) := by rw [← mul_assoc, mul_comm w (a*b)]
    _ = x*y := by rw [hw, one_mul]

theorem refinedSpecProductLift473 (p q : Chart false →ₐ[ℚ] L)
    (hd : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away inversePairDX)))
    (hs : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away sumPairDen))) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃ g : refinedSecondRing d z →ₐ[ℚ] L,
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairLeft a))) = p a) ∧
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairRight a))) = q a) ∧
        (∃! w : L, (g (refinedSecondMap d z (refinedFirstMap d d)) *
          g (refinedSecondMap d z (refinedNormalNum d z))) * w = 1) := by
  obtain ⟨d,z,h,g,hl,hr,hu,hv⟩ := refinedSpecEvalLift p q hd hs
  exact ⟨d,z,h,g,hl,hr,pairedInverse473 _ _ hu hv⟩

end Q473.Legendre473
