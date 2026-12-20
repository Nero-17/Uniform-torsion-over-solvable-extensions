import Q473Plus.Effect.ProductCurve
import Q473Plus.Effect.DegreeFamilyBound

namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K : Type} [Field K] {T B : Scheme.{0}}

noncomputable def wholeCurveProduct (t : T ⟶ Spec (CommRingCat.of K))
    (s : B ⟶ Spec (CommRingCat.of K)) : GeometricFamily K where
  X := pullback t s
  B := B
  π := pullback.snd t s
  t := s
  base := Set.univ
  total := Set.univ

theorem whole_curve_product_bound (t : T ⟶ Spec (CommRingCat.of K))
    (s : B ⟶ Spec (CommRingCat.of K)) [IsIntegral T] [IsProper t]
    (dim : topologicalKrullDim T = 1) (Z : Set T) (cl : IsClosed Z)
    (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint K) ∈ Z)
    {m : ℕ} (bound : Z.ncard ≤ m) :
    Degree.familyBound (wholeCurveProduct t s) m := by
  intro b hb
  have cart : IsPullback (pullback.fst t s) (pullback.snd t s) t s :=
    IsPullback.of_hasPullback t s
  obtain ⟨_, fin, le⟩ := product_curve_count t dim Z cl proper cover
    (wholeCurveProduct t s) (pullback.fst t s) cart b hb
  exact ⟨fin, le.trans bound⟩

end Q473Plus.Effect.Payload.GeometricFamily
