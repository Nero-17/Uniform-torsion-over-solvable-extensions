import Tate98M7
import Tate98L3

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables
open Q473Plus.Regular80F7

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
local notation "V" => (Standard A.dim)
local notation "Frame" => (V ≃+ (division A.Points 3))
local notation "Gal" => (Field.absoluteGaloisGroup K)
attribute [local instance] frameAction98L3

theorem inverseFinite106P5 (h : GeometricUniformisation) [Finite (AddAut V)]
    {Γ L : Type} [Group Γ] [Fintype Γ] [Field L] [Algebra K L]
    [MulSemiringAction Γ L] [FaithfulSMul Γ L] [SMulCommClass Γ K L]
    [MulAction Γ Frame] (ρ : Gal →* Γ) (onto : Function.Surjective ρ)
    (fac : ∀ (σ : Gal) (n : Frame), ρ σ • n = σ • n) :
    ∃ v : AddAut V → L, evalPoint84 L (AddAut V) v ∈ freeOpen84 L (AddAut V) ∧
    ∃ u : Frame ≃ {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = v ((g * i)⁻¹)},
      (u (geo12Frame A h)).val = (fun i => v i⁻¹) ∧
      (∀ (σ : Gal) n i, (u (σ • n)).val i = ρ σ • (u n).val i) ∧
      (∀ (σ : Gal) (y z : {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = v ((g * i)⁻¹)}),
        (∀ i, z.val i = ρ σ • y.val i) → u.symm z = σ • u.symm y) ∧
      ∀ (σ : Gal) (n : Frame), (∀ x : ↥(division A.Points 3), σ • x.val = x.val) ↔
        ∀ i, ρ σ • (u n).val i = (u n).val i := by
  have commute : ∀ (τ : Γ) (n : Frame) (g : AddAut V),
      τ • change84G5 A n g = change84G5 A (τ • n) g := by
    intro τ n g
    obtain ⟨σ, rfl⟩ := onto τ
    rw [fac, fac, commute98L3]
  obtain ⟨v, hv, ho⟩ := framePoint98M7 (L := L) A (geo12Frame A h) commute
  have free := (evalPoint84_mem L (AddAut V) v).mp ho
  have hf : ∀ g : AddAut V, (∀ i, v ((g * i)⁻¹) = v i⁻¹) → g = 1 := by
    intro g hg
    apply free g
    funext i
    change v (i * g⁻¹) = v i
    simpa only [mul_inv_rev, inv_inv] using hg i⁻¹
  obtain ⟨u, base, equiv, _⟩ := orbitFiber90H5 A commute (geo12Frame A h)
    (fun i => v i⁻¹) hf (by
      intro τ g hg i
      change v ((g * i)⁻¹) = τ • v i⁻¹
      rw [mul_inv_rev]
      exact hv τ g hg i⁻¹)
  have gal (σ : Gal) (n : Frame) (i : AddAut V) :
      (u (σ • n)).val i = ρ σ • (u n).val i := by
    rw [← fac σ n]
    exact equiv (ρ σ) n i
  refine ⟨v, ho, u, base, gal, ?_, ?_⟩
  · intro σ y z hz
    apply u.injective
    rw [u.apply_symm_apply]
    apply Subtype.ext
    funext i
    rw [gal, u.apply_symm_apply, hz]
  · intro σ n
    constructor
    · intro hx i
      have hn : σ • n = n := by
        apply AddEquiv.ext
        intro j
        exact Subtype.ext (hx (n j))
      rw [← gal, hn]
    · intro hi x
      have hn : σ • n = n := by
        apply u.injective
        apply Subtype.ext
        funext i
        exact (gal σ n i).trans (hi i)
      obtain ⟨i, rfl⟩ := n.surjective x
      exact congrArg (fun a : Frame => (a i).val) hn

end Q473Plus.Cad.Fiber7
