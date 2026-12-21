import Legendre473RefinedFourSchemeCover

noncomputable section
namespace Q473.Legendre473
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def refinedPairDenominator : Bool × Bool → sumPairRing :=
  fourPrincipalElement inversePairDX sumPairDen
    (inverseRefinedDen inversePairDelta inversePairDX)
    (inverseRefinedDen inversePairCubic sumPairDen)

abbrev refinedPairLocalization (i : Bool × Bool) :=
  Localization.Away (refinedPairDenominator i)

def refinedAwayMap473 {A : Type} [CommRing A] (d : A) (z : A) :
    Localization.Away d := algebraMap A (Localization.Away d) z

def refinedPairMap473 (i : Bool × Bool) :
    sumPairRing → refinedPairLocalization i :=
  refinedAwayMap473 (A := sumPairRing) (refinedPairDenominator i)

variable {L : Type} [Field L] [Algebra ℚ L]

private theorem refinedTensorPair473 {A : Type} [CommRing A] [Algebra ℚ A]
    (p q : A →ₐ[ℚ] L) :
    ∃ f : (A ⊗[ℚ] A) →ₐ[ℚ] L,
      (∀ z : A, f (z ⊗ₜ[ℚ] (1 : A)) = p z) ∧
      (∀ z : A, f ((1 : A) ⊗ₜ[ℚ] z) = q z) := by
  refine ⟨Algebra.TensorProduct.lift p q (fun a b => mul_comm (p a) (q b)), ?_, ?_⟩
  · intro z
    simp
  · intro z
    simp

private theorem refinedLiftOfSpan473 {A : Type} [CommRing A] [Algebra ℚ A]
    (den : Bool × Bool → A) (top : Ideal.span (Set.range den) = ⊤)
    (f : A →ₐ[ℚ] L) :
    ∃ i : Bool × Bool, IsUnit (f (den i)) ∧
      ∃ g : Localization.Away (den i) →ₐ[ℚ] L,
        ∀ z : A, g (refinedAwayMap473 (den i) z) = f z := by
  have ex : ∃ i : Bool × Bool, f (den i) ≠ 0 := by
    by_contra! h
    have le : Ideal.span (Set.range den) ≤ RingHom.ker f.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    rw [top] at le
    have hz : f 1 = 0 := le (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
    exact one_ne_zero ((map_one f).symm.trans hz)
  obtain ⟨i, hi⟩ := ex
  have hu := isUnit_iff_ne_zero.mpr hi
  refine ⟨i, hu, IsLocalization.Away.liftAlgHom (den i) hu, ?_⟩
  intro z
  unfold refinedAwayMap473
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] <;> rfl

private theorem refinedLiftOfCover473 {A : Type} [CommRing A] [Algebra ℚ A]
    (a b c d : A)
    (cover : ∀ P : PrimeSpectrum A, P ∈ PrimeSpectrum.basicOpen a ∨
      P ∈ PrimeSpectrum.basicOpen b ∨ P ∈ PrimeSpectrum.basicOpen c ∨
      P ∈ PrimeSpectrum.basicOpen d)
    (f : A →ₐ[ℚ] L) :
    ∃ i : Bool × Bool, IsUnit (f (fourPrincipalElement a b c d i)) ∧
      ∃ g : Localization.Away (fourPrincipalElement a b c d i) →ₐ[ℚ] L,
        ∀ z : A, g (refinedAwayMap473 (fourPrincipalElement a b c d i) z) = f z :=
  refinedLiftOfSpan473 (fourPrincipalElement a b c d) (fourPrincipalSpan a b c d cover) f

theorem refined_pair_lift (f : sumPairRing →ₐ[ℚ] L) :
    ∃ i : Bool × Bool, IsUnit (f (refinedPairDenominator i)) ∧
      ∃ g : refinedPairLocalization i →ₐ[ℚ] L,
        ∀ z : sumPairRing, g (refinedPairMap473 i z) = f z := by
  exact refinedLiftOfCover473 (A := sumPairRing) (L := L) inversePairDX sumPairDen
    (inverseRefinedDen inversePairDelta inversePairDX)
    (inverseRefinedDen inversePairCubic sumPairDen) inverse_refined_cover f

theorem refined_pair_chart_lift (p q : Chart false →ₐ[ℚ] L) :
    ∃ i : Bool × Bool, ∃ g : refinedPairLocalization i →ₐ[ℚ] L,
      (∀ z : Chart false, g (refinedPairMap473 i (sumPairLeft z)) = p z) ∧
      (∀ z : Chart false, g (refinedPairMap473 i (sumPairRight z)) = q z) := by
  obtain ⟨f, hl, hr⟩ := refinedTensorPair473 p q
  obtain ⟨i, _, g, hg⟩ := refined_pair_lift f
  exact ⟨i, g, fun z => (hg (sumPairLeft z)).trans (hl z),
    fun z => (hg (sumPairRight z)).trans (hr z)⟩

end Q473.Legendre473
