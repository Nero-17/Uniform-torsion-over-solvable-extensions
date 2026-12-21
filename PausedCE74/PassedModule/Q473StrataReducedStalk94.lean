import Mathlib

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem reducedStalkBase94 {X B : Scheme} (p : X ⟶ B) [AlgebraicGeometry.IsReduced X]
    (b : B) : AlgebraicGeometry.IsReduced (pullback p (B.fromSpecStalk b)) := by
  let Y := pullback p (B.fromSpecStalk b)
  let j : Y ⟶ X := pullback.fst p (B.fromSpecStalk b)
  refine @isReduced_of_isReduced_stalk Y ?_
  intro y
  let x := j y
  have hs : p x ⤳ b := by
    apply (show Set.range (B.fromSpecStalk b) = {z | z ⤳ b} from Scheme.range_fromSpecStalk).le
    refine ⟨pullback.snd p (B.fromSpecStalk b) y,?_⟩
    change _ = p (pullback.fst p (B.fromSpecStalk b) y)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  let u := Spec.map (p.stalkMap x) ≫ Spec.map (B.presheaf.stalkSpecializes hs)
  have hu : X.fromSpecStalk x ≫ p = u ≫ B.fromSpecStalk b := by
    simp [u, Category.assoc]
  let l : Spec (X.presheaf.stalk x) ⟶ Y := pullback.lift _ _ hu
  have hl : l ≫ j = X.fromSpecStalk x := pullback.lift_fst _ _ hu
  let c := IsLocalRing.closedPoint (X.presheaf.stalk x)
  have hy : l c = y := by
    apply j.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hl]
    exact Scheme.fromSpecStalk_closedPoint
  suffices H : _root_.IsReduced (Y.presheaf.stalk (l c)) by
    rw [hy] at H
    exact H
  have iso : IsIso (Scheme.stalkClosedPointTo (l ≫ j)) := by
    exact (congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ X =>
      IsIso (Scheme.stalkClosedPointTo f)) hl).mpr (by
        rw [Scheme.stalkClosedPointTo_fromSpecStalk]
        infer_instance)
  have hi : IsIso (j.stalkMap (l c) ≫ Scheme.stalkClosedPointTo l) := by
    rw [← Scheme.stalkClosedPointTo_comp]
    exact iso
  have inj : Function.Injective (Scheme.stalkClosedPointTo l).hom := by
    intro a d e
    obtain ⟨a,rfl⟩ := j.stalkMap_surjective (l c) a
    obtain ⟨d,rfl⟩ := j.stalkMap_surjective (l c) d
    have eq : a = d := (ConcreteCategory.bijective_of_isIso
      (j.stalkMap (l c) ≫ Scheme.stalkClosedPointTo l)).1 e
    rw [eq]
  constructor
  intro z hz
  apply inj
  rw [map_zero]
  exact (hz.map (Scheme.stalkClosedPointTo l).hom).eq_zero

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
