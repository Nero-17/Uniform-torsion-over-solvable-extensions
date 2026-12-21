import Legendre473RefinedLiftImage

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem kernelCoverUnits473 {A K : Type} [CommRing A] [Field K]
    [Algebra ℚ A] [Algebra ℚ K] (f : A →ₐ[ℚ] K) (x y a b : A)
    (hx : f x = 0) (hy : f y = 0)
    (cover : ∀ P : PrimeSpectrum A, P ∈ PrimeSpectrum.basicOpen x ∨
      P ∈ PrimeSpectrum.basicOpen y ∨ P ∈ PrimeSpectrum.basicOpen a ∨
      P ∈ PrimeSpectrum.basicOpen b) : IsUnit (f a) ∨ IsUnit (f b) := by
  have hp : (RingHom.ker f.toRingHom).IsPrime := by
    constructor
    · intro ht
      have h1 : (1 : A) ∈ RingHom.ker f.toRingHom := by
        rw [ht]
        exact Submodule.mem_top
      change f 1 = 0 at h1
      exact one_ne_zero ((map_one f).symm.trans h1)
    · intro r s h
      change f (r * s) = 0 at h
      rw [map_mul, mul_eq_zero] at h
      exact h
  have hc := cover ⟨RingHom.ker f.toRingHom, hp⟩
  change f x ≠ 0 ∨ f y ≠ 0 ∨ f a ≠ 0 ∨ f b ≠ 0 at hc
  exact ((hc.resolve_left (not_not.mpr hx)).resolve_left (not_not.mpr hy)).imp
    isUnit_iff_ne_zero.mpr isUnit_iff_ne_zero.mpr

private theorem projectionOfLift473
    {A B K : Type} [CommRing A] [CommRing B] [CommRing K]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ K]
    {X : Scheme.{0}} (u : Spec (.of K) ⟶ X)
    (j : X ⟶ Spec (.of B)) (f : B →ₐ[ℚ] K)
    (hu : u ≫ j = Spec.map (CommRingCat.ofHom f.toRingHom)) :
    ∀ i : A →ₐ[ℚ] B, u ≫ j ≫ Spec.map (CommRingCat.ofHom i.toRingHom) =
      Spec.map (CommRingCat.ofHom (f.comp i).toRingHom) := by
  intro i
  rw [← Category.assoc, hu, ← Spec.map_comp]
  rfl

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
  have units := kernelCoverUnits473 f inversePairDX sumPairDen
    (inverseRefinedDen inversePairDelta inversePairDX)
    (inverseRefinedDen inversePairCubic sumPairDen) hx hy inverse_refined_cover
  have cases' : ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      IsUnit (f (inverseRefinedDen d z)) := by
    rcases units with h | h
    · exact ⟨inversePairDelta, inversePairDX, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨inversePairCubic, sumPairDen, Or.inr ⟨rfl, rfl⟩, h⟩
  obtain ⟨d, z, hdz, hu⟩ := cases'
  obtain ⟨u, he, unique⟩ := refined_actual_lift473 f d z hu
  refine ⟨d, z, hdz, u, ⟨he, ?_⟩, fun v hv => unique v hv.1⟩
  exact projectionOfLift473 (A := Chart false) (B := sumPairRing) (K := L)
    u (refinedSpecSecond d z ≫ refinedSpecFirst d) f he

end Q473.Legendre473
