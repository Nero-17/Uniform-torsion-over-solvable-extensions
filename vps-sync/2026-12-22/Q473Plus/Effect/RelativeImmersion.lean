import Mathlib
namespace Q473Plus.Effect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {X Y Z B C D : Scheme.{0}} {f : X ⟶ B} {g : Y ⟶ C} {h : Z ⟶ D}
    {i : X ⟶ Y} {j : Y ⟶ Z} {u : B ⟶ C} {v : C ⟶ D}

theorem relative_immersion_comp (ei : i ≫ g = f ≫ u) (ej : j ≫ h = g ≫ v)
    (hi : IsImmersion (pullback.lift i f ei)) (hj : IsImmersion (pullback.lift j g ej)) :
    IsImmersion (pullback.lift (i ≫ j) f (show (i ≫ j) ≫ h = f ≫ u ≫ v by
      rw [Category.assoc,ej,← Category.assoc,ei,Category.assoc])) := by
  let t := pullback.lift j g ej
  let l : pullback g u ⟶ pullback (pullback.snd h v) u :=
    pullback.lift (pullback.fst g u ≫ t) (pullback.snd g u) (by
      simp only [t,Category.assoc,pullback.lift_snd,pullback.condition])
  have sq : IsPullback (pullback.fst g u) l t (pullback.fst (pullback.snd h v) u) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback (pullback.snd h v) u)
    · simp only [l,t,pullback.lift_snd]
      exact IsPullback.of_hasPullback g u
    · simp only [l,pullback.lift_fst]
  have hl : IsImmersion l := MorphismProperty.of_isPullback (P := @IsImmersion) sq hj
  have eq : pullback.lift (i ≫ j) f (show (i ≫ j) ≫ h = f ≫ u ≫ v by
      rw [Category.assoc,ej,← Category.assoc,ei,Category.assoc]) =
      pullback.lift i f ei ≫ l ≫ (pullbackLeftPullbackSndIso h v u).hom := by
    apply pullback.hom_ext <;> simp [l,t]
  rw [eq]
  infer_instance

theorem relative_immersion_pullback (sq : IsPullback i f g u) :
    IsImmersion (pullback.lift i f sq.w) := by
  have eq : pullback.lift i f sq.w = sq.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  rw [eq]
  infer_instance
#print axioms relative_immersion_comp
#print axioms relative_immersion_pullback
end Q473Plus.Effect
