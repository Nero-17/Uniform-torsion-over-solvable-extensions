import B10
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {g p : ℕ} [Fact p.Prime]

theorem comparison_unique_C10
    (F G : geometricTate U.variety p ≃ₗ[ℤ_[p]] geometricTate A p)
    (hF : ∀ x n, ((F x).val n).val = residuePointEquiv U (x.val n).val)
    (hG : ∀ x n, ((G x).val n).val = residuePointEquiv U (x.val n).val) :
    F = G := by
  apply LinearEquiv.ext
  intro x
  exact residue_comparison_B10 U x (G x) (hG x) (F x) (hF x)

theorem frame_unique_C10
    (w v : geometricTate U.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]))
    (h : ∀ x n, residuePointEquiv U ((w.symm x).val n).val =
      residuePointEquiv U ((v.symm x).val n).val) : w = v := by
  apply LinearEquiv.ext
  intro y
  apply w.symm.injective
  rw [w.symm_apply_apply]
  have he := (residue_ext_B10 U (w.symm (v y)) (v.symm (v y))).mp (h (v y))
  rw [v.symm_apply_apply] at he
  exact he.symm
end Q473Plus
