import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace Q473.CE74.Spread934

set_option backward.isDefEq.respectTransparency false

private lemma flatPreStalk {X Y : Scheme.{u}} (p : X ⟶ Y)
    [Flat p] [IsPreimmersion p] (x : X) : IsIso (p.stalkMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, p.stalkMap_surjective x⟩
  algebraize [(p.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap p x) (p.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

private lemma cancelSmooth {A B C : CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ C)
    [IsIso b] (h : (a ≫ b).hom.FormallySmooth) : a.hom.FormallySmooth := by
  have hh : ((a ≫ b) ≫ inv b).hom.FormallySmooth :=
    h.comp (RingHom.FormallySmooth.of_bijective
      (f := (inv b).hom) (ConcreteCategory.bijective_of_isIso (inv b)))
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hh

private lemma transportStalkSmooth {Y Z : Scheme.{u}} {a b : Y ⟶ Z}
    (h : a = b) (y : Y) (hb : (b.stalkMap y).hom.FormallySmooth) :
    (a.stalkMap y).hom.FormallySmooth := by
  cases h
  exact hb

variable {X S : Scheme.{u}} [IsIntegral S] (f : X ⟶ S) [LocallyOfFinitePresentation f]

local instance fiberLfp (η : S) : LocallyOfFinitePresentation (f.fiberToSpecResidueField η) :=
  MorphismProperty.pullback_snd _ _ inferInstance

theorem smooth_generic (η : S) (hη : IsGenericPoint η Set.univ)
    (y : f.fiber η) (hy : y ∈ (f.fiberToSpecResidueField η).smoothLocus) :
    f.fiberι η y ∈ f.smoothLocus := by
  haveI : Flat (S.fromSpecResidueField η) := by
    apply Flat.of_stalkMap
    intro z
    apply RingHom.Flat.of_isField
    rw [S.fromSpecResidueField_apply, hη.eq (genericPoint_spec S)]
    exact Field.toIsField S.functionField
  haveI : Flat (f.fiberι η) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsIso ((f.fiberι η).stalkMap y) := flatPreStalk _ _
  rw [Scheme.Hom.mem_smoothLocus] at hy ⊢
  apply cancelSmooth _ ((f.fiberι η).stalkMap y)
  rw [← Scheme.Hom.stalkMap_comp]
  refine transportStalkSmooth (f.fiber_fac η) y ?_
  rw [Scheme.Hom.stalkMap_comp]
  haveI : IsIso ((S.fromSpecResidueField η).stalkMap (f.fiberToSpecResidueField η y)) :=
    flatPreStalk _ _
  exact (RingHom.FormallySmooth.of_bijective
    (f := ((S.fromSpecResidueField η).stalkMap (f.fiberToSpecResidueField η y)).hom)
    (ConcreteCategory.bijective_of_isIso _)).comp hy

end Q473.CE74.Spread934
