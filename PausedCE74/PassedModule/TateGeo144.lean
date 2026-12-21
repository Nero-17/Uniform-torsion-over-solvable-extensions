import A1
import TateGeo143
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))

theorem canonicalIso144 :
    IsIso ((overChange A (residueSpecMap K L) U.variety.obj).symm
      (U.eval U.variety.obj (𝟙 U.variety.obj))) := by
  have h := section_iso143 U (compareModel136 U U) (compareModelBijective136 U U)
  exact (congrArg (fun z => IsIso ((overChange A (residueSpecMap K L) U.variety.obj).symm z))
    (compareModelEval136 U U U.variety.obj (𝟙 U.variety.obj))).mp h

noncomputable def canonicalArrow144 :
    U.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj := by
  letI := canonicalIso144 U
  exact asIso ((overChange A (residueSpecMap K L) U.variety.obj).symm
    (U.eval U.variety.obj (𝟙 U.variety.obj)))

theorem canonicalEval144 (T) (x : U.variety.sections T) :
    fiberSections52A1 A U.variety (canonicalArrow144 U) T x = U.eval T x := by
  have h : U.eval U.variety.obj ((compareModel136 U U).app U.variety.obj (𝟙 U.variety.obj)) =
      overChange A (residueSpecMap K L) U.variety.obj (canonicalArrow144 U).hom := by
    refine (compareModelEval136 U U U.variety.obj (𝟙 U.variety.obj)).trans ?_
    exact ((overChange A (residueSpecMap K L) U.variety.obj).apply_symm_apply _).symm
  exact (fiberSectionEval65 (canonicalArrow144 U) U (compareModel136 U U) h T x).trans
    (compareModelEval136 U U T x)

theorem canonicalAdd144 (T) (x y : U.variety.sections T) :
    fiberSections52A1 A U.variety (canonicalArrow144 U) T (x + y) =
      fiberSections52A1 A U.variety (canonicalArrow144 U) T x +
      fiberSections52A1 A U.variety (canonicalArrow144 U) T y := by
  rw [canonicalEval144, canonicalEval144, canonicalEval144, map_add]

end Q473Plus.Effect.RankTables

