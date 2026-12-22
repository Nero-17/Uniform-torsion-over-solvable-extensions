import Mathlib

namespace Q473Plus.Dominance
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem geometricallyIntegral_of_dense {K : Type} [Field K] {U X : Scheme.{0}}
    (i : U ⟶ X) (f : X ⟶ Spec (CommRingCat.of K)) [IsReduced X] [QuasiCompact i]
    [IsDominant i] [GeometricallyIntegral (i ≫ f)] : GeometricallyIntegral f := by
  have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isDominant i
  constructor
  intro L _ y Z a b h
  have : Flat a := MorphismProperty.of_isPullback h.flip (show Flat y from inferInstance)
  have : IsIntegral (pullback i a) :=
    GeometricallyIntegral.geometrically_isIntegral y _ _
      ((IsPullback.of_hasPullback i a).paste_vert h)
  let j := pullback.snd i a
  have hj : IsDominant j := inferInstance
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨?_, IsSchemeTheoreticallyDominant.isReduced j⟩
  apply (irreducibleSpace_def _).mpr
  have hir := (IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn
  rw [Set.image_univ] at hir
  change IsIrreducible (Set.univ : Set Z)
  rw [← j.denseRange.closure_eq]
  exact hir.closure

#print axioms geometricallyIntegral_of_dense
end Q473Plus.Dominance
