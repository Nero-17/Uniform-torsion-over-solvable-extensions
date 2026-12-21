import TateNative125Chart
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
variable {B : Scheme} (U : Over B)

noncomputable def schemeObj130 (T : Over B) : Over B :=
  Over.mk (pullback.fst T.hom U.hom ≫ T.hom)

noncomputable def schemeMap130 {S T : Over B} (u : S ⟶ T) :
    schemeObj130 U S ⟶ schemeObj130 U T :=
  Over.homMk (pullback.lift (pullback.fst S.hom U.hom ≫ u.left)
    (pullback.snd S.hom U.hom) (by rw [Category.assoc, Over.w, pullback.condition]))
    (by
      change _ ≫ pullback.fst T.hom U.hom ≫ T.hom = pullback.fst S.hom U.hom ≫ S.hom
      rw [pullback.lift_fst_assoc, Category.assoc, Over.w])

@[simp, reassoc] theorem schemeMapFst130 {S T : Over B} (u : S ⟶ T) :
    (schemeMap130 U u).left ≫ pullback.fst T.hom U.hom = pullback.fst S.hom U.hom ≫ u.left :=
  pullback.lift_fst _ _ _

@[simp, reassoc] theorem schemeMapSnd130 {S T : Over B} (u : S ⟶ T) :
    (schemeMap130 U u).left ≫ pullback.snd T.hom U.hom = pullback.snd S.hom U.hom :=
  pullback.lift_snd _ _ _

noncomputable def schemeCover130 : Over B ⥤ Over B where
  obj := schemeObj130 U
  map := schemeMap130 U
  map_id T := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp
  map_comp u v := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp [Category.assoc]

noncomputable def schemeProjection130 : schemeCover130 U ⟶ 𝟭 _ where
  app T := Over.homMk (pullback.fst T.hom U.hom) (by rfl)
  naturality S T u := by
    apply Over.OverMorphism.ext
    exact schemeMapFst130 U u

noncomputable def schemeMark130 (T : Over B) : (schemeCover130 U).obj T ⟶ U :=
  Over.homMk (pullback.snd T.hom U.hom) pullback.condition.symm

end Q473Plus.Effect.RankTables
