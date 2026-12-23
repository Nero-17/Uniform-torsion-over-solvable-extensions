import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Q473Glued1240

universe u

set_option backward.isDefEq.respectTransparency false in
theorem global_properties {A S : Scheme.{u}} (f : A ⟶ S) (U : S.OpenCover)
    (proper : ∀ i, IsProper (pullback.snd f (U.f i)))
    (smooth : ∀ i, Smooth (pullback.snd f (U.f i)))
    (connected : ∀ i, GeometricallyConnected (pullback.snd f (U.f i))) :
    IsProper f ∧ Smooth f ∧ GeometricallyConnected f := by
  refine ⟨(IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) U).mpr proper,
    ?_, ?_⟩
  · apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (U.pullback₁ f)).mpr
    intro i
    change Smooth (pullback.fst f (U.f i) ≫ f)
    rw [pullback.condition]
    have hs := smooth i
    infer_instance
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  let i := U.idx (y (IsLocalRing.closedPoint K))
  have sub : Set.range y ⊆ Set.range (U.f i) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact U.covers _
  let t := IsOpenImmersion.lift (U.f i) y sub
  have fac : t ≫ U.f i = y := IsOpenImmersion.lift_fac _ _ _
  haveI := connected i
  rw [← fac]
  exact GeometricallyConnected.geometrically_connectedSpace
    (f := pullback.snd f (U.f i)) t _ _
    (IsPullback.of_right' (h₂₁ := t) (IsPullback.of_hasPullback f (t ≫ U.f i))
      (IsPullback.of_hasPullback f (U.f i)))

end AlgebraicGeometry.Q473Glued1240
