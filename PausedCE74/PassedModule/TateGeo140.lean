import TateGeo138
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))

noncomputable def compatibleResidue140 (p : ℕ) :
    {x : (n : ℕ) → ↥(division U.variety.Points (p^n)) //
      ∀ n, (x n).val = p • (x (n+1)).val} ≃
    {y : (n : ℕ) → ↥(division A.Points (p^n)) //
      ∀ n, (y n).val = p • (y (n+1)).val} where
  toFun x := ⟨fun n => residueLevel138 U (p^n) (x.val n), fun n =>
    (residueTransition138 U (p^n) (p^(n+1)) p (x.val n) (x.val (n+1))).2 (x.property n)⟩
  invFun y := ⟨fun n => (residueLevel138 U (p^n)).symm (y.val n), by
    intro n
    apply (residueTransition138 U (p^n) (p^(n+1)) p _ _).1
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact y.property n⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact (residueLevel138 U (p^n)).symm_apply_apply (x.val n)
  right_inv y := by
    apply Subtype.ext
    funext n
    exact (residueLevel138 U (p^n)).apply_symm_apply (y.val n)

theorem compatibleFixed140 (p : ℕ) (s : Gal L)
    (x : {z : (n : ℕ) → ↥(division U.variety.Points (p^n)) //
      ∀ n, (z n).val = p • (z (n+1)).val}) :
    (∀ n, (show Gal K from residueRestriction K L s) •
      ((compatibleResidue140 U p x).val n).val = ((compatibleResidue140 U p x).val n).val) ↔
    (∀ n, s • (x.val n).val = (x.val n).val) := by
  apply forall_congr'
  intro n
  change (show Gal K from residueRestriction K L s) • residuePointEquiv U (x.val n).val =
    residuePointEquiv U (x.val n).val ↔ _
  rw [← residuePointEquiv_smul, (residuePointEquiv U).injective.eq_iff]

end Q473Plus
