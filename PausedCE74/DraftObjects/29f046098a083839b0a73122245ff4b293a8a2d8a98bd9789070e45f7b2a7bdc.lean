import Legendre473RefinedLiftImage

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem refined_kernel_lift473 {L : Type} [Field L] [Algebra ℚ L]
    (f : sumPairRing →ₐ[ℚ] L) (hx : f inversePairDX = 0) (hy : f sumPairDen = 0) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃! u : Spec (.of L) ⟶ Spec (.of (refinedSecondRing d z)),
        u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) =
          Spec.map (CommRingCat.ofHom f.toRingHom) ∧
        ∀ i : Chart false →ₐ[ℚ] sumPairRing,
          u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
            Spec.map (CommRingCat.ofHom i.toRingHom) =
              Spec.map (CommRingCat.ofHom (f.comp i).toRingHom) := by
  let P : PrimeSpectrum sumPairRing := ⟨RingHom.ker f.toRingHom, by
    constructor
    · intro htop
      have h1 : (1 : sumPairRing) ∈ RingHom.ker f.toRingHom := by
        rw [htop]
        trivial
      change f 1 = 0 at h1
      exact one_ne_zero ((map_one f).symm.trans h1)
    · intro a b hab
      change f (a * b) = 0 at hab
      rw [map_mul, mul_eq_zero] at hab
      exact hab⟩
  have cases' : ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      IsUnit (f (inverseRefinedDen d z)) := by
    rcases inverse_refined_cover P with h | h | h | h
    · exact (h hx).elim
    · exact (h hy).elim
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, isUnit_iff_ne_zero.mpr h⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, isUnit_iff_ne_zero.mpr h⟩
  obtain ⟨d, z, hdz, hu⟩ := cases'
  obtain ⟨u, he, unique⟩ := refined_actual_lift473 f d z hu
  refine ⟨d, z, hdz, u, ⟨he, ?_⟩, fun v hv => unique v hv.1⟩
  intro i
  rw [← Category.assoc, he, ← Spec.map_comp]
  rfl

end Q473.Legendre473
