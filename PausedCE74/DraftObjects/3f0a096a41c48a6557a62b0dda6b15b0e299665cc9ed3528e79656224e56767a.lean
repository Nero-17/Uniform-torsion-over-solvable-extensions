import Legendre473RefinedFourSchemeCover

noncomputable section
namespace Q473.Legendre473
open scoped TensorProduct

def refinedPairDenominator : Bool × Bool → sumPairRing :=
  fourPrincipalElement inversePairDX sumPairDen
    (inverseRefinedDen inversePairDelta inversePairDX)
    (inverseRefinedDen inversePairCubic sumPairDen)

abbrev refinedPairLocalization (i : Bool × Bool) :=
  Localization.Away (refinedPairDenominator i)

def refinedPairMap473 (i : Bool × Bool) :
    sumPairRing →+* refinedPairLocalization i :=
  algebraMap sumPairRing (Localization.Away (refinedPairDenominator i))

variable {L : Type} [Field L] [Algebra ℚ L]

theorem refined_pair_lift (f : sumPairRing →ₐ[ℚ] L) :
    ∃ i : Bool × Bool, IsUnit (f (refinedPairDenominator i)) ∧
      ∃ g : refinedPairLocalization i →ₐ[ℚ] L,
        ∀ z : sumPairRing, g (refinedPairMap473 i z) = f z := by
  have ex : ∃ i : Bool × Bool, f (refinedPairDenominator i) ≠ 0 := by
    by_contra! h
    have le : Ideal.span (Set.range refinedPairDenominator) ≤ RingHom.ker f.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    have top : Ideal.span (Set.range refinedPairDenominator) = ⊤ :=
      finite_pair_refined_unit_ideal
    rw [top] at le
    have hz : f 1 = 0 := le (show (1 : sumPairRing) ∈ (⊤ : Ideal sumPairRing) from trivial)
    exact one_ne_zero ((map_one f).symm.trans hz)
  obtain ⟨i, hi⟩ := ex
  have hu := isUnit_iff_ne_zero.mpr hi
  refine ⟨i, hu, IsLocalization.Away.liftAlgHom (refinedPairDenominator i) hu, ?_⟩
  intro z
  unfold refinedPairMap473
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] <;> rfl

theorem refined_pair_chart_lift (p q : Chart false →ₐ[ℚ] L) :
    ∃ i : Bool × Bool, ∃ g : refinedPairLocalization i →ₐ[ℚ] L,
      (∀ z : Chart false, g (refinedPairMap473 i (sumPairLeft z)) = p z) ∧
      (∀ z : Chart false, g (refinedPairMap473 i (sumPairRight z)) = q z) := by
  let f : sumPairRing →ₐ[ℚ] L :=
    Algebra.TensorProduct.lift p q (fun a b => mul_comm (p a) (q b))
  obtain ⟨i, _, g, hg⟩ := refined_pair_lift f
  refine ⟨i, g, ?_, ?_⟩
  · intro z
    rw [hg]
    change f (z ⊗ₜ[ℚ] (1 : Chart false)) = p z
    simp [f]
  · intro z
    rw [hg]
    change f ((1 : Chart false) ⊗ₜ[ℚ] z) = q z
    simp [f]

end Q473.Legendre473
