import Tate70C12

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {p : ℕ} [Fact p.Prime]
    (w : geometricTate U.variety p ≃ₗ[ℤ_[p]] geometricTate A p)
    (h : ∀ x n, ((w x).val n).val = residuePointEquiv U (x.val n).val)

include h in
theorem inverse_level_D12 (y : geometricTate A p) (n : ℕ) :
    ((w.symm y).val n).val = (residuePointEquiv U).symm (y.val n).val := by
  rw [inverse_unique_C12 U w h, inverse_layers_B12]

include h in
theorem inverse_action_D12 (s : Gal L) (y : geometricTate A p) :
    w.symm (primaryGaloisRep A p (residueRestriction K L s) y) =
      primaryGaloisRep U.variety p s (w.symm y) := by
  apply (residue_ext_B10 U _ _).mp
  intro n
  change residuePointEquiv U
      ((w.symm (primaryGaloisRep A p (residueRestriction K L s) y)).val n).val =
    residuePointEquiv U (s • ((w.symm y).val n).val)
  rw [residuePointEquiv_smul, inverse_level_D12 U w h, inverse_level_D12 U w h,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] <;> rfl

include h in
theorem inverse_frame_unique_D12 {g : ℕ}
    (b : geometricTate A p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]))
    (s : Gal L) (v : FourPairs (Fin (2*g)) → ℤ_[p]) :
    ∃! x : geometricTate U.variety p,
      x = primaryGaloisRep U.variety p s ((w.trans b).symm v) ∧
      ∀ n, residuePointEquiv U (x.val n).val =
        ((primaryGaloisRep A p (residueRestriction K L s) (b.symm v)).val n).val := by
  let y := primaryGaloisRep A p (residueRestriction K L s) (b.symm v)
  refine ⟨w.symm y, ⟨inverse_action_D12 U w h s (b.symm v), ?_⟩, ?_⟩
  · intro n
    rw [inverse_level_D12 U w h, AddEquiv.apply_symm_apply]
  · intro z hz
    apply (residue_ext_B10 U _ _).mp
    intro n
    rw [inverse_level_D12 U w h, AddEquiv.apply_symm_apply]
    exact hz.2 n

end Q473Plus

