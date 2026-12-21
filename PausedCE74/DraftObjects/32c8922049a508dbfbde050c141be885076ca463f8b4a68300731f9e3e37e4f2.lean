import Legendre473RefinedPairLift

noncomputable section
namespace Q473.Legendre473
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def refinedSecondFactor (d z : sumPairRing) :=
  d^2 + (4 - sumPairLeft (x false) - sumPairRight (x false))*z^2

abbrev refinedFirstRing (d : sumPairRing) := Localization.Away d
def refinedFirstMap (d : sumPairRing) : sumPairRing →ₐ[ℚ] refinedFirstRing d :=
  IsScalarTower.toAlgHom ℚ sumPairRing (refinedFirstRing d)

def refinedNormalNum (d z : sumPairRing) : refinedFirstRing d :=
  refinedFirstMap d (refinedSecondFactor d z) *
    (IsLocalization.Away.invSelf (S := refinedFirstRing d) d)^2

abbrev refinedSecondRing (d z : sumPairRing) := Localization.Away (refinedNormalNum d z)
def refinedSecondMap (d z : sumPairRing) : refinedFirstRing d →ₐ[ℚ] refinedSecondRing d z :=
  IsScalarTower.toAlgHom ℚ (refinedFirstRing d) (refinedSecondRing d z)

variable {L : Type} [Field L] [Algebra ℚ L]

private theorem refinedTwoAway473 {A : Type} [CommRing A] [Algebra ℚ A]
    (d : A) (f : A →ₐ[ℚ] L) (hd : IsUnit (f d)) :
    ∃ g : Localization.Away d →ₐ[ℚ] L,
      ∀ z : A, g (refinedAwayMap473 d z) = f z := by
  refine ⟨IsLocalization.Away.liftAlgHom d hd, fun z => ?_⟩
  unfold refinedAwayMap473
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] <;> rfl

private theorem refinedFactorUnits473 {A : Type} [CommRing A] [Algebra ℚ A]
    (f : A →ₐ[ℚ] L) (d w : A) (h : IsUnit (f (d * w))) :
    IsUnit (f d) ∧ IsUnit (f w) := by
  rw [map_mul] at h
  exact isUnit_mul_iff.mp h

theorem refined_inverse_two_lifts (f : sumPairRing →ₐ[ℚ] L) (d z : sumPairRing)
    (hu : IsUnit (f (inverseRefinedDen d z))) :
    IsUnit (f d) ∧ IsUnit (f (refinedSecondFactor d z)) ∧
    ∃ g : refinedFirstRing d →ₐ[ℚ] L, (∀ a, g (refinedFirstMap d a) = f a) ∧
      IsUnit (g (refinedNormalNum d z)) ∧
      ∃ h : refinedSecondRing d z →ₐ[ℚ] L,
        (∀ b, h (refinedSecondMap d z b) = g b) ∧
        (∀ a, h (refinedSecondMap d z (refinedFirstMap d (sumPairLeft a))) =
          f (sumPairLeft a)) ∧
        (∀ a, h (refinedSecondMap d z (refinedFirstMap d (sumPairRight a))) =
          f (sumPairRight a)) := by
  change IsUnit (f (d * refinedSecondFactor d z)) at hu
  obtain ⟨hd, hn⟩ := refinedFactorUnits473 (A := sumPairRing) (L := L)
    f d (refinedSecondFactor d z) hu
  obtain ⟨g, hg⟩ := refinedTwoAway473 (A := sumPairRing) (L := L) d f hd
  change ∀ a : sumPairRing, g (refinedFirstMap d a) = f a at hg
  let j := IsLocalization.Away.invSelf (S := refinedFirstRing d) d
  have hj : refinedFirstMap d d * j = 1 :=
    IsLocalization.Away.mul_invSelf (S := refinedFirstRing d) d
  have hj' : IsUnit (g j) := by
    have hv := congrArg g hj
    rw [map_mul, map_one] at hv
    exact isUnit_iff_ne_zero.mpr (fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv)
  have hnum : IsUnit (g (refinedNormalNum d z)) := by
    unfold refinedNormalNum
    rw [map_mul, map_pow, hg]
    exact hn.mul (hj'.pow 2)
  obtain ⟨h, hh⟩ := refinedTwoAway473 (A := refinedFirstRing d) (L := L)
    (refinedNormalNum d z) g hnum
  change ∀ b : refinedFirstRing d, h (refinedSecondMap d z b) = g b at hh
  exact ⟨hd, hn, g, hg, hnum, h, hh, fun a => (hh _).trans (hg (sumPairLeft a)),
    fun a => (hh _).trans (hg (sumPairRight a))⟩

theorem refined_pair_selected_units (f : sumPairRing →ₐ[ℚ] L) :
    IsUnit (f inversePairDX) ∨ IsUnit (f sumPairDen) ∨
    (IsUnit (f inversePairDelta) ∧
      IsUnit (f (refinedSecondFactor inversePairDelta inversePairDX))) ∨
    (IsUnit (f inversePairCubic) ∧
      IsUnit (f (refinedSecondFactor inversePairCubic sumPairDen))) := by
  obtain ⟨⟨i,j⟩, hu, _⟩ := refined_pair_lift f
  cases i <;> cases j
  · exact Or.inl hu
  · exact Or.inr (Or.inl hu)
  · have h := refined_inverse_two_lifts f inversePairDelta inversePairDX hu
    exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩))
  · have h := refined_inverse_two_lifts f inversePairCubic sumPairDen hu
    exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1⟩))

end Q473.Legendre473

