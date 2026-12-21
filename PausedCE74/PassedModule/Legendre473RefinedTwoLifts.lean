import Legendre473RefinedPairLift

noncomputable section
namespace Q473.Legendre473
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def refinedPolynomial473 {A : Type} [CommRing A] (d z u v : A) : A :=
  d^2 + (4 - u - v) * z^2

def refinedSecondFactor (d z : sumPairRing) : sumPairRing :=
  refinedPolynomial473 (A := sumPairRing) d z (sumPairLeft (x false)) (sumPairRight (x false))

def refinedFirstGeneric473 {A : Type} [CommRing A] [Algebra ℚ A] (d : A) :
    A →ₐ[ℚ] Localization.Away d :=
  IsScalarTower.toAlgHom ℚ A (Localization.Away d)

def refinedNumGeneric473 {A : Type} [CommRing A] [Algebra ℚ A] (d w : A) :
    Localization.Away d :=
  refinedFirstGeneric473 d w * (IsLocalization.Away.invSelf (S := Localization.Away d) d)^2

abbrev refinedFirstRing (d : sumPairRing) := Localization.Away d
def refinedFirstMap (d : sumPairRing) : sumPairRing →ₐ[ℚ] refinedFirstRing d :=
  refinedFirstGeneric473 (A := sumPairRing) d

def refinedNormalNum (d z : sumPairRing) : refinedFirstRing d :=
  refinedNumGeneric473 (A := sumPairRing) d (refinedSecondFactor d z)

abbrev refinedSecondRing (d z : sumPairRing) := Localization.Away (refinedNormalNum d z)
def refinedSecondMap (d z : sumPairRing) : refinedFirstRing d →ₐ[ℚ] refinedSecondRing d z :=
  refinedFirstGeneric473 (A := refinedFirstRing d) (refinedNormalNum d z)

variable {L : Type} [Field L] [Algebra ℚ L]

private theorem refinedTwoAway473 {A : Type} [CommRing A] [Algebra ℚ A]
    (d : A) (f : A →ₐ[ℚ] L) (hd : IsUnit (f d)) :
    ∃ g : Localization.Away d →ₐ[ℚ] L,
      ∀ z : A, g (refinedAwayMap473 d z) = f z := by
  refine ⟨IsLocalization.Away.liftAlgHom d hd, fun z => ?_⟩
  unfold refinedAwayMap473
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] <;> rfl

theorem refinedUnitFactors473 {A : Type} [CommRing A] (a b : A)
    (h : IsUnit (a * b)) : IsUnit a ∧ IsUnit b := by
  obtain ⟨u, hu⟩ := h
  have hv : (a * b) * (↑u⁻¹ : A) = 1 := by rw [← hu, Units.mul_inv]
  have ha : a * (b * (↑u⁻¹ : A)) = 1 := by rw [← mul_assoc]; exact hv
  have hb : b * (a * (↑u⁻¹ : A)) = 1 := by rw [← mul_assoc, mul_comm b a]; exact hv
  exact ⟨⟨⟨a, b * ↑u⁻¹, ha, (mul_comm _ _).trans ha⟩, rfl⟩,
    ⟨⟨b, a * ↑u⁻¹, hb, (mul_comm _ _).trans hb⟩, rfl⟩⟩

private theorem refinedTwoGeneric473 {A : Type} [CommRing A] [Algebra ℚ A]
    (f : A →ₐ[ℚ] L) (d w : A) (hu : IsUnit (f (d * w))) :
    IsUnit (f d) ∧ IsUnit (f w) ∧
    ∃ g : Localization.Away d →ₐ[ℚ] L, (∀ a, g (refinedFirstGeneric473 d a) = f a) ∧
      IsUnit (g (refinedNumGeneric473 d w)) ∧
      ∃ h : Localization.Away (refinedNumGeneric473 d w) →ₐ[ℚ] L,
        ∀ b, h (refinedFirstGeneric473 (refinedNumGeneric473 d w) b) = g b := by
  rw [map_mul] at hu
  obtain ⟨hd, hn⟩ := refinedUnitFactors473 _ _ hu
  obtain ⟨g, hg⟩ := refinedTwoAway473 d f hd
  change ∀ a : A, g (refinedFirstGeneric473 d a) = f a at hg
  have hj : IsUnit (IsLocalization.Away.invSelf (S := Localization.Away d) d) := by
    have hu' : IsUnit (algebraMap A (Localization.Away d) d *
        IsLocalization.Away.invSelf (S := Localization.Away d) d) := by
      rw [IsLocalization.Away.mul_invSelf]
      exact isUnit_one
    exact (refinedUnitFactors473 _ _ hu').2
  have hnum : IsUnit (g (refinedNumGeneric473 d w)) := by
    unfold refinedNumGeneric473
    rw [map_mul, map_pow, hg]
    exact hn.mul ((hj.map g).pow 2)
  obtain ⟨h, hh⟩ := refinedTwoAway473 (refinedNumGeneric473 d w) g hnum
  exact ⟨hd, hn, g, hg, hnum, h, hh⟩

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
  obtain ⟨hd, hn, g, hg, hnum, h, hh⟩ :=
    refinedTwoGeneric473 (A := sumPairRing) (L := L) f d (refinedSecondFactor d z) hu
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

