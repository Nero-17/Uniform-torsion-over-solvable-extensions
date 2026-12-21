import TateGeo137
import Tate52A1

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))

theorem inverse_action138 (s : Gal L) (y : A.Points) :
    (residuePointEquiv U).symm ((show Gal K from residueRestriction K L s) • y) =
      s • (residuePointEquiv U).symm y := by
  apply (residuePointEquiv U).injective
  rw [AddEquiv.apply_symm_apply, residuePointEquiv_smul, AddEquiv.apply_symm_apply]

noncomputable def residueLevel138 (m : ℕ) :
    ↥(division U.variety.Points m) ≃+ ↥(division A.Points m) where
  toFun x := ⟨residuePointEquiv U x.val, by
    change m • residuePointEquiv U x.val = 0
    rw [← map_nsmul, show m • x.val = 0 from x.property, map_zero]⟩
  invFun y := ⟨(residuePointEquiv U).symm y.val, by
    change m • (residuePointEquiv U).symm y.val = 0
    rw [← map_nsmul, show m • y.val = 0 from y.property, map_zero]⟩
  left_inv x := Subtype.ext ((residuePointEquiv U).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((residuePointEquiv U).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (residuePointEquiv U) x.val y.val)

theorem residueTransition138 (m n k : ℕ) (x : division U.variety.Points m)
    (y : division U.variety.Points n) :
    (residueLevel138 U m x).val = k • (residueLevel138 U n y).val ↔ x.val = k • y.val := by
  change residuePointEquiv U x.val = k • residuePointEquiv U y.val ↔ _
  rw [← map_nsmul, (residuePointEquiv U).injective.eq_iff]

theorem residueFixed138 (s : Gal L) (m : ℕ) :
    (∀ y : division A.Points m, (show Gal K from residueRestriction K L s) • y.val = y.val) ↔
    (∀ x : division U.variety.Points m, s • x.val = x.val) := by
  constructor
  · intro h x
    apply (residuePointEquiv U).injective
    rw [residuePointEquiv_smul]
    exact h (residueLevel138 U m x)
  · intro h y
    apply (residuePointEquiv U).symm.injective
    rw [inverse_action138]
    exact h ((residueLevel138 U m).symm y)

end Q473Plus
