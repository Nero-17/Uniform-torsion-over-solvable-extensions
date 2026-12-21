import B10
import B12

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {p : ℕ} [Fact p.Prime]

theorem inverse_comparison_C12 (x : geometricTate U.variety p)
    (y : geometricTate A p)
    (h : ∀ n, (y.val n).val = residuePointEquiv U (x.val n).val) :
    (geo44Tower U.variety A (residuePointEquiv U) p).symm y = x := by
  apply (residue_ext_B10 U _ _).mp
  intro n
  rw [inverse_layers_B12, AddEquiv.apply_symm_apply, h n]

theorem inverse_unique_C12 (w : geometricTate U.variety p ≃ₗ[ℤ_[p]] geometricTate A p)
    (h : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val) :
    w.symm = (geo44Tower U.variety A (residuePointEquiv U) p).symm := by
  apply LinearEquiv.ext
  intro y
  symm
  apply inverse_comparison_C12 U
  intro n
  simpa only [w.apply_symm_apply] using h (w.symm y) n

theorem inverse_transition_C12 (w : geometricTate U.variety p ≃ₗ[ℤ_[p]] geometricTate A p)
    (h : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val)
    (y : geometricTate A p) (m n k : ℕ) :
    ((w.symm y).val m).val = k • ((w.symm y).val n).val ↔
    (y.val m).val = k • (y.val n).val := by
  rw [inverse_unique_C12 U w h]
  exact inverse_transition_B12 (residuePointEquiv U) y m n k

theorem inverse_compatible_C12 (w : geometricTate U.variety p ≃ₗ[ℤ_[p]] geometricTate A p)
    (h : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val)
    (y : geometricTate A p)
    (z : {a : (n : ℕ) → ↥(division A.Points (p^n)) //
      ∀ n, (a n).val = p • (a (n+1)).val})
    (hz : ∀ n, (z.val n).val = (y.val n).val) (n : ℕ) :
    (((compatibleResidue140 U p).symm z).val n).val = ((w.symm y).val n).val := by
  rw [inverse_unique_C12 U w h]
  exact compatible_inverse_B12 U y z hz n

end Q473Plus
