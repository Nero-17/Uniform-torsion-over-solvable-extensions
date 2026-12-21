import Tate94J3
import Tate94J5

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
local notation "V" => (Standard A.dim)
local notation "Frame" => (V ≃+ (division A.Points 3))

noncomputable def onDivision98L5 (σ : Gal K) : AddAut ↥(division A.Points 3) where
  toFun x := ⟨σ • x.val, by
    change (3 : ℕ) • (σ • x.val) = 0
    rw [← smul_nsmul, show (3 : ℕ) • x.val = 0 from x.property, smul_zero]⟩
  invFun x := ⟨σ⁻¹ • x.val, by
    change (3 : ℕ) • (σ⁻¹ • x.val) = 0
    rw [← smul_nsmul, show (3 : ℕ) • x.val = 0 from x.property, smul_zero]⟩
  left_inv x := Subtype.ext (inv_smul_smul σ x.val)
  right_inv x := Subtype.ext (smul_inv_smul σ x.val)
  map_add' x y := Subtype.ext (smul_add σ x.val y.val)

noncomputable def frameAction98L5 : MulAction (Gal K) Frame where
  smul σ n := n.trans (onDivision98L5 A σ)
  one_smul n := by
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (one_smul (Gal K) (n x).val)
  mul_smul σ τ n := by
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (mul_smul σ τ (n x).val)

attribute [local instance] frameAction98L5

theorem inverseFiber98L5 (h : GeometricUniformisation)
    (w : AddAut V → AlgebraicClosure K)
    (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Gal K) g, change84G5 A (geo12Frame A h) g = σ • geo12Frame A h →
      ∀ i, w (g * i) = σ • w i) :
    ∃ u : Frame ≃ {y : AddAut V → AlgebraicClosure K // ∃ g : AddAut V, ∀ i, y i = w (g * i)},
      (u (geo12Frame A h)).val = w ∧
      (∀ (σ : Gal K) (y z : {y : AddAut V → AlgebraicClosure K // ∃ g : AddAut V, ∀ i, y i = w (g * i)}),
        (∀ i, z.val i = σ • y.val i) → u.symm z = σ • u.symm y) ∧
      ∀ (σ : Gal K) (t : V ≃ₗ[ZMod 3] V),
        (∀ x : ↥(division A.Points 3), σ • x.val = x.val) ↔
        ∀ i, σ • (u (orbit94J3 A h t)).val i = (u (orbit94J3 A h t)).val i := by
  obtain ⟨u, base, _, _, inverse, fixed⟩ :=
    inverseGal94J5 A (Γ := Gal K) (fun _ _ _ => rfl) (geo12Frame A h) w free twist
  refine ⟨u, base, inverse, ?_⟩
  intro σ t
  rw [← fixed]
  constructor
  · intro hx
    apply AddEquiv.ext
    intro i
    exact Subtype.ext (hx (orbit94J3 A h t i))
  · intro he x
    obtain ⟨i, rfl⟩ := (orbit94J3 A h t).surjective x
    exact congrArg (fun n : Frame => (n i).val) he

end Q473Plus.Cad.Fiber7

