import Tate72D12

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] geometricTate A 3)
    (h : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val)

def levelOneSetoid_E12 {F : Type} [Field F] (B : AbelianVariety F) :
    Setoid (geometricTate B 3) :=
  Setoid.ker (fun x : geometricTate B 3 => (x.val 1).val)

noncomputable def frameQuotient_E12
    (hw : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val) :
    Quotient (levelOneSetoid_E12 U.variety) ≃ Quotient (levelOneSetoid_E12 A) where
  toFun := Quotient.map w (by
    intro x y he
    change (x.val 1).val = (y.val 1).val at he
    change ((w x).val 1).val = ((w y).val 1).val
    rw [hw, hw, he])
  invFun := Quotient.map w.symm (by
    intro x y he
    change (x.val 1).val = (y.val 1).val at he
    change ((w.symm x).val 1).val = ((w.symm y).val 1).val
    rw [inverse_level_D12 U w hw, inverse_level_D12 U w hw, he])
  left_inv x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact congrArg (Quotient.mk (levelOneSetoid_E12 U.variety)) (w.symm_apply_apply a)
  right_inv y := by
    refine Quotient.inductionOn y ?_
    intro a
    exact congrArg (Quotient.mk (levelOneSetoid_E12 A)) (w.apply_symm_apply a)

include h in
theorem inverse_frame_E12 {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3))
    (y : geometricTate A 3) (v : Fin r → ZMod 3)
    (hv : (e v).val = (y.val 1).val) :
    ((e.trans (residueLevel138 U 3).symm) v).val = ((w.symm y).val 1).val := by
  rw [inverse_level_D12 U w h]
  apply (residuePointEquiv U).injective
  rw [AddEquiv.apply_symm_apply]
  change (residueLevel138 U 3 ((residueLevel138 U 3).symm (e v))).val = (y.val 1).val
  rw [AddEquiv.apply_symm_apply, hv]

end Q473Plus
