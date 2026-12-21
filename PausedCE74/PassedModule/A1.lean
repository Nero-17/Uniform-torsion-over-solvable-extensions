import TateGeo139

open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {W : AbelianVariety L}
    (i : W.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W D.variety)
    (h : D.eval W.obj (f.app W.obj (𝟙 W.obj)) =
      overChange A (residueSpecMap K L) W.obj i.hom)

include h in
theorem fiberSectionEval65 (T) (x : W.sections T) :
    fiberSections52A1 A W i T x = D.eval T (f.app T x) := by
  have hx : W.restrict (show T ⟶ W.obj from x) (𝟙 W.obj) = x :=
    Category.comp_id (show T ⟶ W.obj from x)
  have hh := f.natural (show T ⟶ W.obj from x) (𝟙 W.obj)
  rw [hx] at hh
  rw [hh, D.natural, h]
  exact overChange_natural A (residueSpecMap K L) (show T ⟶ W.obj from x) i.hom

include h in
theorem fiberSectionAdd65 (T) (x y : W.sections T) :
    fiberSections52A1 A W i T (x + y) =
      fiberSections52A1 A W i T x + fiberSections52A1 A W i T y := by
  simp only [fiberSectionEval65 i D f h, map_add]

include h in
theorem fiberSectionInverseAdd65 (T)
    (x y : A.sections ((Over.map (residueSpecMap K L)).obj T)) :
    (fiberSections52A1 A W i T).symm (x + y) =
      (fiberSections52A1 A W i T).symm x + (fiberSections52A1 A W i T).symm y := by
  apply (fiberSections52A1 A W i T).injective
  rw [fiberSectionAdd65 i D f h, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include h in
theorem fiberSectionBijective65 (T) : Function.Bijective (f.app T) := by
  have he : (fun x => f.app T x) =
      fun x => (D.eval T).symm (fiberSections52A1 A W i T x) := by
    funext x
    rw [fiberSectionEval65 i D f h, AddEquiv.symm_apply_apply]
  change Function.Bijective (fun x => f.app T x)
  rw [he]
  exact (D.eval T).symm.bijective.comp (fiberSections52A1 A W i T).bijective

end Q473Plus.Effect.RankTables
