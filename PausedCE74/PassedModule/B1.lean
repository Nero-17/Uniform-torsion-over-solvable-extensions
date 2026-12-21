import A1
import TateGeo131Inverse

open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {W : AbelianVariety L}
    (i : W.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W D.variety)
    (h : D.eval W.obj (f.app W.obj (𝟙 W.obj)) =
      overChange A (residueSpecMap K L) W.obj i.hom)

noncomputable def fiberInverse66 : GroundMap D.variety W :=
  pullbackGroundInverse131 D W f (fiberSectionBijective65 i D f h)

theorem fiberInverseIdentities66 :
    (∀ T x, (fiberInverse66 i D f h).app T (f.app T x) = x) ∧
    (∀ T y, f.app T ((fiberInverse66 i D f h).app T y) = y) :=
  pullbackGroundIdentities131 D W f (fiberSectionBijective65 i D f h)

theorem fiberInverseEval66 (T) (y : D.variety.sections T) :
    (fiberInverse66 i D f h).app T y = (fiberSections52A1 A W i T).symm (D.eval T y) := by
  apply (fiberSections52A1 A W i T).injective
  rw [fiberSectionEval65 i D f h, (fiberInverseIdentities66 i D f h).2,
    Equiv.apply_symm_apply]

theorem fiberInverseNatural66 {S T} (v : S ⟶ T) (y : D.variety.sections T) :
    (fiberInverse66 i D f h).app S (D.variety.restrict v y) =
      W.restrict v ((fiberInverse66 i D f h).app T y) := by
  apply (fiberSectionBijective65 i D f h S).injective
  rw [(fiberInverseIdentities66 i D f h).2, f.natural, (fiberInverseIdentities66 i D f h).2]

theorem fiberInverseAdd66 (T) (x y : D.variety.sections T) :
    (fiberInverse66 i D f h).app T (x + y) =
      (fiberInverse66 i D f h).app T x + (fiberInverse66 i D f h).app T y := by
  simp only [fiberInverseEval66 i D f h, map_add, fiberSectionInverseAdd65 i D f h]

end Q473Plus.Effect.RankTables
