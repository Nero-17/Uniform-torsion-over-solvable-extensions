import Tate90H3
import Tate90H5

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)
local notation "V" => (Standard A.dim)
local notation "Frame" => (V ≃+ (division A.Points 3))

noncomputable def orbit94J3 : (V ≃ₗ[ZMod 3] V) ≃ Frame where
  toFun u := u.toAddEquiv.trans (geo12Frame A h)
  invFun n := change80F3 (threeStandardEquiv A h)
    ((threePrimaryDivisionEquiv A.Points).trans n.symm)
  left_inv u := by
    apply LinearEquiv.ext
    intro x
    apply (geo12Frame A h).injective
    rw [change90H3]
    exact (threePrimaryDivisionEquiv A.Points).apply_symm_apply (geo12Frame A h (u x))
  right_inv n := by
    apply AddEquiv.ext
    intro x
    change geo12Frame A h (change80F3 (threeStandardEquiv A h)
      ((threePrimaryDivisionEquiv A.Points).trans n.symm) x) = n x
    rw [change90H3]
    exact (threePrimaryDivisionEquiv A.Points).apply_symm_apply (n x)

theorem fiber94J3 {Γ L : Type*} [Group Γ] [MulAction Γ Frame] [MulAction Γ L]
    (commute : ∀ (σ : Γ) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g)
    (w : AddAut V → L)
    (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, change84G5 A (geo12Frame A h) g = σ • geo12Frame A h →
      ∀ i, w (g * i) = σ • w i) :
    ∃ v : (V ≃ₗ[ZMod 3] V) ≃ {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)},
      (v (LinearEquiv.refl (ZMod 3) V)).val = w ∧
      ∀ (σ : Γ) t i, (v ((orbit94J3 A h).symm (σ • orbit94J3 A h t))).val i =
        σ • (v t).val i := by
  obtain ⟨u, base, gal, _⟩ := orbitFiber90H5 A commute (geo12Frame A h) w free twist
  refine ⟨(orbit94J3 A h).trans u, ?_, ?_⟩
  · have hb : orbit94J3 A h (LinearEquiv.refl (ZMod 3) V) = geo12Frame A h := by
      apply AddEquiv.ext
      intro x
      rfl
    rw [Equiv.trans_apply, hb]
    exact base
  · intro σ t i
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply]
    exact gal σ (orbit94J3 A h t) i

end Q473Plus.Cad.Fiber7

