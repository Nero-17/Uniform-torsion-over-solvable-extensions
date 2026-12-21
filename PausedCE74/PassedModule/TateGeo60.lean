import TateGeo49
import TateGeo59

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

theorem geo60_same_kernel :
    ∃ a : Field.absoluteGaloisGroup K → (Standard A.dim ≃ₗ[ZMod 3] Standard A.dim),
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ, ⇑((a σ)⁻¹) = ⇑(geo7Rep A (geo12Frame A h) σ)) ∧
      (∀ σ, a σ = 1 ↔ σ ∈ (geo7Rep A (geo12Frame A h)).ker) ∧
      (geo7Rep A (geo12Frame A h)).ker = geo29Congruence A h ∧
      (∀ σ, σ ∈ geo29Congruence A h ↔
        ∀ x : geometricTate A 3, ∃ y : geometricTate A 3,
          primaryGaloisRep A 3 σ x - x = (3 : ℕ) • y) := by
  letI := threeModule ↥(primary 3 A.Points)
  obtain ⟨a, hone, hmul, _, act⟩ := geometricMarkedTowerAction A h
  have same (σ : Field.absoluteGaloisGroup K) :
      ⇑((a σ)⁻¹) = ⇑(geo7Rep A (geo12Frame A h) σ) :=
    (geo59RecoverFrame A h σ _).mp (act σ)
  refine ⟨a, hone, hmul, same, ?_, (geo29_frame_kernel A h).symm, fun _ => Iff.rfl⟩
  intro σ
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha
    apply Equiv.ext
    intro v
    have hv := congrFun (same σ) v
    rw [ha, inv_one] at hv
    exact hv.symm
  · intro hs
    apply inv_eq_one.mp
    apply LinearEquiv.ext
    intro v
    have hv := congrFun (same σ) v
    rw [hs] at hv
    exact hv

theorem geo60_faithful_quotient :
    let f := geo7Rep A (geo12Frame A h)
    ∃ ψ : (Field.absoluteGaloisGroup K ⧸ f.ker) →* Equiv.Perm (Standard A.dim),
      Function.Injective ψ ∧
      (∀ σ : Field.absoluteGaloisGroup K, ψ (QuotientGroup.mk σ) = f σ) ∧
      0 < f.ker.index ∧ f.ker.index ≤ Nat.card (Equiv.Perm (Standard A.dim)) := by
  let f := geo7Rep A (geo12Frame A h)
  let e := QuotientGroup.quotientKerEquivRange f
  refine ⟨f.range.subtype.comp e.toMonoidHom, ?_, ?_, ?_⟩
  · intro x y he
    exact e.injective (Subtype.ext he)
  · intro σ
    rfl
  · obtain ⟨_, _, _, _, _, _, bounds⟩ := geo49_marked_index A h
    rw [geo29_frame_kernel A h] at bounds
    exact bounds

end Q473Plus.Cad.Fiber7
