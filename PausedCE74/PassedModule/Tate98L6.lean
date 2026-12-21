import Tate94J6

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree Q473Plus.Cad.Fiber7

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U D : PullbackModel A (residueSpecMap K L))
    (h h' : GeometricUniformisation)

noncomputable def compare98L6 :=
  (residueLevel138 U 3).trans (residueLevel138 D 3).symm

theorem compareAction98L6 (s : Gal L) (x : division U.variety.Points 3) :
    compare98L6 U D (geo7Point U.variety s x) =
      geo7Point D.variety s (compare98L6 U D x) := by
  apply Subtype.ext
  change (residuePointEquiv D).symm (residuePointEquiv U (s • x.val)) =
    s • (residuePointEquiv D).symm (residuePointEquiv U x.val)
  rw [residuePointEquiv_smul, inverse_action138]

theorem compareRep98L6 (s : Gal L) :
    geo7Rep D.variety ((geo12Frame U.variety h).trans (compare98L6 U D)) s =
      geo7Rep U.variety (geo12Frame U.variety h) s := by
  apply Equiv.ext
  intro w
  change (geo12Frame U.variety h).symm ((compare98L6 U D).symm
    (geo7Point D.variety s (compare98L6 U D (geo12Frame U.variety h w)))) =
    (geo12Frame U.variety h).symm (geo7Point U.variety s (geo12Frame U.variety h w))
  rw [← compareAction98L6, AddEquiv.symm_apply_apply]

theorem compareField98L6 :
    IntermediateField.fixedField
      (geo7Rep D.variety ((geo12Frame U.variety h).trans (compare98L6 U D))).ker =
    IntermediateField.fixedField (geo7Rep D.variety (geo12Frame D.variety h')).ker := by
  have eq : geo7Rep D.variety ((geo12Frame U.variety h).trans (compare98L6 U D)) =
      geo7Rep U.variety (geo12Frame U.variety h) :=
    MonoidHom.ext (compareRep98L6 U D h)
  rw [eq]
  exact congrArg (fun S : Subgroup (Gal L) => IntermediateField.fixedField S)
    ((kernel94J6 U h h).symm.trans (kernel94J6 D h h'))

end Q473Plus.Effect.RankTables
