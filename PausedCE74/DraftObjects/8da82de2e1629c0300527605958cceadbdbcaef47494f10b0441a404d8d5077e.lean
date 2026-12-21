import Tate102N12

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} {V : AbelianVariety L}
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap V D.variety)
    (bij : ∀ T, Function.Bijective (f.app T)) (a : GeometricUniformisation)

noncomputable def comparisonQuot_P12 :
    Geo16Quot V ≃+ Geo16Quot A :=
  ((geometricQuot473 V 3 1 a).trans
    (residueLevel138 (comparisonModel_N12 D f bij) (3^1))).trans
      (geometricQuot473 A 3 1 a).symm

theorem comparisonPoint_P12 (q : Geo16Quot V) :
    (geometricQuot473 A 3 1 a (comparisonQuot_P12 D f bij a q)).val =
      residuePointEquiv (comparisonModel_N12 D f bij)
        (geometricQuot473 V 3 1 a q).val := by
  change (geometricQuot473 A 3 1 a ((geometricQuot473 A 3 1 a).symm
    (residueLevel138 (comparisonModel_N12 D f bij) (3^1)
      (geometricQuot473 V 3 1 a q)))).val = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem comparisonAction_P12 (s : Gal L) (q : Geo16Quot V) :
    comparisonQuot_P12 D f bij a (geo16Rep V a s q) =
      geo16Rep A a (residueRestriction K L s) (comparisonQuot_P12 D f bij a q) := by
  apply (geometricQuot473 A 3 1 a).injective
  apply Subtype.ext
  rw [comparisonPoint_P12, geo16Rep_apply, geo16Rep_apply, comparisonPoint_P12]
  exact residuePointEquiv_smul (comparisonModel_N12 D f bij) s _

theorem comparisonBack_P12 (s : Gal L) (q : Geo16Quot A) :
    (comparisonQuot_P12 D f bij a).symm (geo16Rep A a (residueRestriction K L s) q) =
      geo16Rep V a s ((comparisonQuot_P12 D f bij a).symm q) := by
  apply (comparisonQuot_P12 D f bij a).injective
  rw [AddEquiv.apply_symm_apply, comparisonAction_P12, AddEquiv.apply_symm_apply]

end Q473Plus.Effect.RankTables
