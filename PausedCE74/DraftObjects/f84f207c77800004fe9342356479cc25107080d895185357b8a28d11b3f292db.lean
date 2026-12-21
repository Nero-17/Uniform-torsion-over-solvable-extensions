import TateGeo85
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {A : AbelianVariety K} {W : AbelianVariety L} {p : ℕ} [Fact p.Prime]

theorem inverse_layers_B12 (u : W.Points ≃+ A.Points) (x : geometricTate A p) (n : ℕ) :
    (((geo44Tower W A u p).symm x).val n).val = u.symm (x.val n).val := by
  apply u.injective
  rw [u.apply_symm_apply, ← geo44Tower_apply, LinearEquiv.apply_symm_apply]

theorem inverse_transition_B12 (u : W.Points ≃+ A.Points) (x : geometricTate A p)
    (m n k : ℕ) :
    (((geo44Tower W A u p).symm x).val m).val =
      k • (((geo44Tower W A u p).symm x).val n).val ↔
      (x.val m).val = k • (x.val n).val := by
  rw [inverse_layers_B12, inverse_layers_B12, ← map_nsmul, u.symm.injective.eq_iff]

theorem inverse_tower_B12 (u : W.Points ≃+ A.Points) (p : ℕ) [Fact p.Prime] :
    (geo44Tower W A u p).symm = geo44Tower A W u.symm p ∧
    (∀ x, geo44Tower A W u.symm p (geo44Tower W A u p x) = x) ∧
    (∀ y, geo44Tower W A u p (geo44Tower A W u.symm p y) = y) := by
  have h : (geo44Tower W A u p).symm = geo44Tower A W u.symm p := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact inverse_layers_B12 u x n
  rw [← h]
  exact ⟨rfl, (geo44Tower W A u p).symm_apply_apply,
    (geo44Tower W A u p).apply_symm_apply⟩

end Q473Plus
