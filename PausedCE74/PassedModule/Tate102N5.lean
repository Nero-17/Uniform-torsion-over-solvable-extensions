import Tate98L3
import Tate98L7

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables
open scoped TensorProduct

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
local notation "V" => (Standard A.dim)
local notation "Frame" => (V ≃+ (division A.Points 3))
local notation "Gal" => (Field.absoluteGaloisGroup K)
local notation "C" => (AlgebraicClosure K)

attribute [local instance] frameAction98L3

local instance closureAction102N5 : DistribMulAction Gal C :=
  inferInstanceAs (DistribMulAction (C ≃ₐ[K] C) C)

local instance closureComm102N5 : SMulCommClass Gal K C := by
  constructor
  intro σ c x
  let τ : C ≃ₐ[K] C := σ
  change τ (c • x) = c • τ x
  exact τ.toLinearEquiv.map_smul c x

theorem inverseTwist102N5 (h : GeometricUniformisation) [Finite (AddAut V)]
    (e : (C ⊗[K] ↥(twist98L7 A (geo12Frame A h) Gal C)) ≃ₗ[C] (AddAut V → C))
    (pure : ∀ (c : C) (v : ↥(twist98L7 A (geo12Frame A h) Gal C)),
      e (c ⊗ₜ[K] v) = c • v.val) :
    ∃ w : AddAut V → C, ∃ u : Frame ≃
        {y : AddAut V → C // ∃ g : AddAut V, ∀ i, y i = w (g * i)},
      (u (geo12Frame A h)).val = w ∧
      (∀ (σ : Gal) n i, (u (σ • n)).val i = σ • (u n).val i) ∧
      (∀ (σ : Gal) (y z : {y : AddAut V → C // ∃ g : AddAut V, ∀ i, y i = w (g * i)}),
        (∀ i, z.val i = σ • y.val i) → u.symm z = σ • u.symm y) ∧
      ∀ (σ : Gal) (t : V ≃ₗ[ZMod 3] V),
        (∀ x : ↥(division A.Points 3), σ • x.val = x.val) ↔
        ∀ i, σ • (u (orbit94J3 A h t)).val i = (u (orbit94J3 A h t)).val i := by
  obtain ⟨w, u, base, gal, _⟩ :=
    orbit98L7 A (geo12Frame A h) (commute98L3 A) e pure
  refine ⟨w, u, base, gal, ?_, ?_⟩
  · intro σ y z hz
    apply u.injective
    rw [u.apply_symm_apply]
    apply Subtype.ext
    funext i
    rw [gal, u.apply_symm_apply, hz]
  · intro σ t
    have fixed : (σ • orbit94J3 A h t = orbit94J3 A h t) ↔
        ∀ i, σ • (u (orbit94J3 A h t)).val i = (u (orbit94J3 A h t)).val i := by
      constructor
      · intro he i
        rw [← gal, he]
      · intro hi
        apply u.injective
        apply Subtype.ext
        funext i
        exact (gal σ _ i).trans (hi i)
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

