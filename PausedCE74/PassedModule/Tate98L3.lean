import Tate94J3
import Tate94J7

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables
open Q473Plus.Regular80F7
open scoped TensorProduct

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
local notation "V" => (Standard A.dim)
local notation "Frame" => (V ≃+ (division A.Points 3))
local notation "Gal" => (Field.absoluteGaloisGroup K)

noncomputable def frameGal98L3 (σ : Gal) (n : Frame) : Frame where
  toFun x := geo7Point A σ (n x)
  invFun y := n.symm (geo7Point A σ⁻¹ y)
  left_inv x := by
    apply n.injective
    exact (n.apply_symm_apply
      (geo7Point A σ⁻¹ (geo7Point A σ (n x)))).trans
        (Subtype.ext (inv_smul_smul σ (n x).val))
  right_inv y := by
    exact (congrArg (geo7Point A σ)
      (n.apply_symm_apply (geo7Point A σ⁻¹ y))).trans
        (Subtype.ext (smul_inv_smul σ y.val))
  map_add' x y := by
    exact (congrArg (geo7Point A σ) (map_add n x y)).trans
      (Subtype.ext (smul_add σ (n x).val (n y).val))

noncomputable section

local instance frameAction98L3 : MulAction Gal Frame where
  smul := frameGal98L3 A
  one_smul n := by
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (one_smul Gal (n x).val)
  mul_smul σ τ n := by
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (mul_smul σ τ (n x).val)

theorem commute98L3 (σ : Gal) (n : Frame) (g : AddAut V) :
    σ • change84G5 A n g = change84G5 A (σ • n) g := by
  apply AddEquiv.ext
  intro x
  rfl

theorem twist98L3 (h : GeometricUniformisation)
    {L : Type} [Field L] [Algebra K L] [MulAction Gal L] [Finite (AddAut V)]
    (U : Submodule K (AddAut V → L))
    (e : (L ⊗[K] U) ≃ₗ[L] (AddAut V → L))
    (pure : ∀ (c : L) (u : U), e (c ⊗ₜ[K] u) = c • u.val)
    (descent : ∀ (u : U) (σ : Gal) (g : AddAut V),
      (∀ x, (geo12Frame A h (g x)).val = σ • (geo12Frame A h x).val) →
      ∀ i, u.val (i * g⁻¹) = σ • u.val i) :
    ∃ u : U, evalPoint84 L _ u.val ∈ freeOpen84 L _ ∧
      ∃ v : (V ≃ₗ[ZMod 3] V) ≃
        {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = u.val ((g * i)⁻¹)},
        (v (LinearEquiv.refl (ZMod 3) V)).val = (fun i => u.val i⁻¹) ∧
        ∀ (σ : Gal) t i, (v ((orbit94J3 A h).symm (σ • orbit94J3 A h t))).val i =
          σ • (v t).val i := by
  obtain ⟨u, ho, hf⟩ := twistedPoint94J7 U e pure
  refine ⟨u, ho, ?_⟩
  apply fiber94J3 A h (commute98L3 A) (fun i => u.val i⁻¹)
  · intro g hg
    apply hf g
    funext i
    change u.val (i * g⁻¹) = u.val i
    simpa only [mul_inv_rev, inv_inv] using hg i⁻¹
  · intro σ g hg i
    rw [mul_inv_rev]
    refine descent u σ g ?_ i⁻¹
    intro x
    exact congrArg (fun n : Frame => (n x).val) hg

end
end Q473Plus.Cad.Fiber7


