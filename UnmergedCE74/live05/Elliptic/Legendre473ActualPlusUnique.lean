import Legendre473ActualPairUnique
import Legendre473LawReduced
import Legendre473LawSmooth
import Legendre473ProperActual

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety

set_option backward.isDefEq.respectTransparency false in
theorem actualPlusUnique (plus other : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (ha : ActualPairAddition plus) (hb : ActualPairAddition other) : plus = other := by
  haveI : IsProper fieldTarget.hom := legendreToBase_proper
  haveI : Smooth fieldTarget.hom := legendreToBase_smooth
  haveI : Smooth (fieldTarget ⨯ fieldTarget).hom := Law.prod_smooth fieldTarget fieldTarget
  apply Law.ext (fieldTarget ⨯ fieldTarget) fieldTarget
  intro L inst s u
  obtain ⟨r, rfl⟩ := Spec.map_surjective s
  letI : Algebra ℚ L := r.hom.toAlgebra
  letI : CharZero L := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ L).injective
    simpa only [map_natCast] using h⟩
  obtain ⟨p, hp⟩ := (fieldPointEquiv L).surjective (u ≫ prod.fst)
  obtain ⟨q, hq⟩ := (fieldPointEquiv L).surjective (u ≫ prod.snd)
  have hu : prod.lift (fieldPoint p) (fieldPoint q) = u := by
    apply prod.hom_ext
    · rw [prod.lift_fst]
      exact hp
    · rw [prod.lift_snd]
      exact hq
  rw [← hu]
  exact actualPairAddition_unique_on_fields plus other ha hb L p q

theorem actualPairVariety_unique (plus other : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (ha : ActualPairAddition plus) (hb : ActualPairAddition other) :
    actualPairVariety plus ha = actualPairVariety other hb := by
  cases actualPlusUnique plus other ha hb
  rfl

end Q473.Legendre473
