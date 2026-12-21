import Tate98L6
import Tate80F11
import TateGeo143
open CategoryTheory

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree Q473Plus.Cad.Fiber7
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K}
    (U : PullbackModel A (residueSpecMap K L))
    (h h' : GeometricUniformisation)

theorem samePoint106P6 (x : division U.variety.Points 3) :
    (compareF11 U U).pts x.val = x.val := by
  change (U.eval (geometricSpec L)).symm (U.eval (geometricSpec L) x.val) = x.val
  exact (U.eval (geometricSpec L)).symm_apply_apply _

theorem sameFrame106P6 (w : Standard U.variety.dim) :
    (((geo12Frame U.variety h).trans (compare98L6 U U)) w).val =
      (compareF11 U U).pts (geo12Frame U.variety h w).val := by
  rw [samePoint106P6]
  exact congrArg Subtype.val ((residueLevel138 U 3).symm_apply_apply
    (geo12Frame U.variety h w))

theorem sameField106P6 :
    IntermediateField.fixedField
      (geo7Rep U.variety ((geo12Frame U.variety h).trans (compare98L6 U U))).ker =
    IntermediateField.fixedField
      ((geo7Rep A (geo12Frame A h')).ker.comap (residueRestriction K L)) := by
  exact (compareField98L6 U U h h').trans
    (congrArg (fun S : Subgroup (Gal L) => IntermediateField.fixedField S)
      (kernel94J6 U h' h').symm)

theorem sectionIso106P6 (D : PullbackModel A (residueSpecMap K L)) :
    IsIso ((overChange A (residueSpecMap K L) U.variety.obj).symm
      (D.eval U.variety.obj ((compareF11 D U).app U.variety.obj (𝟙 U.variety.obj)))) := by
  apply section_iso143 D (compareF11 D U)
  intro T
  exact ⟨(show Function.LeftInverse ((compareF11 U D).app T)
    ((compareF11 D U).app T) from inverseF11 D U T).injective,
    fun y => ⟨(compareF11 U D).app T y, inverseF11 U D T y⟩⟩

end Q473Plus.Effect.RankTables

