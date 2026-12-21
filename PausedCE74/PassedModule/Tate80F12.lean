import Tate76E12
import TateGeo16
import TateGeo2

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.Fiber7

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (analytic : GeometricUniformisation)

include analytic in
theorem level_mk_F12 (x y : geometricTate A 3) :
    (x.val 1).val = (y.val 1).val ↔
      (QuotientAddGroup.mk x : Geo16Quot A) = QuotientAddGroup.mk y := by
  rw [← (geometricQuot473 A 3 1 analytic).injective.eq_iff]
  constructor
  · intro h
    apply Subtype.ext
    rw [geometricQuot473_apply A analytic 3 1 x, geometricQuot473_apply A analytic 3 1 y]
    exact h
  · intro h
    have he := congrArg Subtype.val h
    rw [geometricQuot473_apply A analytic 3 1 x, geometricQuot473_apply A analytic 3 1 y] at he
    exact he

include analytic in
theorem level_three_F12 (x y : geometricTate A 3) :
    (x.val 1).val = (y.val 1).val ↔ ∃ z : geometricTate A 3, x - y = (3 : ℕ) • z := by
  rw [level_mk_F12 A analytic, ← geometricThreeReduction_kernel A analytic (x - y)]
  change _ ↔ geometricQuot473 A 3 1 analytic
    ((QuotientAddGroup.mk x : Geo16Quot A) - QuotientAddGroup.mk y) = 0
  rw [map_sub, sub_eq_zero, (geometricQuot473 A 3 1 analytic).injective.eq_iff]

noncomputable def level_compare_F12 (a : GeometricUniformisation) :
    Quotient (levelOneSetoid_E12 A) ≃ Geo16Quot A := by
  let f : Quotient (levelOneSetoid_E12 A) → Geo16Quot A :=
    Quotient.lift (fun x => QuotientAddGroup.mk x)
      (fun x y h => (level_mk_F12 A a x y).mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro s t he
    exact Quotient.sound ((level_mk_F12 A a s t).mpr he)
  · intro y
    refine Quotient.inductionOn y ?_
    intro x
    exact ⟨Quotient.mk _ x, rfl⟩

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
    (U : PullbackModel A (residueSpecMap K L))
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] geometricTate A 3)

noncomputable def modThree_F12 (a : GeometricUniformisation)
    (hw : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val) :
    Geo16Quot U.variety ≃ Geo16Quot A :=
  ((level_compare_F12 U.variety a).symm.trans (frameQuotient_E12 U w hw)).trans
    (level_compare_F12 A a)

theorem modThree_inverse_F12 (a : GeometricUniformisation)
    (hw : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val)
    (x : geometricTate A 3) :
    (modThree_F12 A U w a hw).symm (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (w.symm x) := by
  change (level_compare_F12 U.variety a) ((frameQuotient_E12 U w hw).symm
    ((level_compare_F12 A a).symm ((level_compare_F12 A a) (Quotient.mk _ x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Q473Plus
