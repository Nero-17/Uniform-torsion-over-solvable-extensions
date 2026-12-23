import Mathlib

open CategoryTheory

namespace AlgebraicGeometry.Q473Fiber1240

universe u

private theorem descend {K : Type u} [Field K] {Z : Scheme.{u}}
    (π : Z ⟶ Spec (.of K))
    (h : Smooth (Limits.pullback.snd π
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))) :
    Smooth π := by
  let Ω : Type u := AlgebraicClosure K
  let g : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  apply MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := g)
  · exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  · exact h

/-- Smoothness of each fiber after extension to an algebraic closure
of its residue field suffices for a flat, locally finitely presented family. -/
theorem smooth_of_geometric_fibers {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [LocallyOfFinitePresentation f]
    (h : ∀ y : Y, Smooth (Limits.pullback.snd (f.fiberToSpecResidueField y)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (Y.residueField y) (AlgebraicClosure (Y.residueField y))))))) :
    Smooth f := by
  apply Smooth.of_smooth_fiberToSpecResidueField f
  intro y
  exact descend (K := Y.residueField y) (f.fiberToSpecResidueField y) (h y)

end AlgebraicGeometry.Q473Fiber1240

#print axioms AlgebraicGeometry.Q473Fiber1240.smooth_of_geometric_fibers
