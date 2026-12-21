import TateGeo29

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables
open Q473Plus.Cad

theorem geo49_marked_index {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation) :
    ∃ a : Field.absoluteGaloisGroup K → (Standard A.dim ≃ₗ[ZMod 3] Standard A.dim),
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ, a σ = 1 ↔ σ ∈ geo29Congruence A h) ∧
      (geo29Congruence A h).Normal ∧ (geo29Congruence A h).FiniteIndex ∧
      0 < (geo29Congruence A h).index ∧
      (geo29Congruence A h).index ≤ Nat.card (Equiv.Perm (Standard A.dim)) := by
  letI := threeModule ↥(primary 3 A.Points)
  let m := actualThreeMarking A h
  let r := reduceTowerThree ℤ_[3] (primary 3 A.Points)
  obtain ⟨a, hone, hmul, _, act⟩ := geometricMarkedTowerAction A h
  refine ⟨a, hone, hmul, ?_, geo29_normal_index A h⟩
  intro σ
  rw [geo29_eq A h, geo15_metric_congruence A h]
  have step (x : geometricTate A 3) :
      m.symm (r (primaryGaloisRep A 3 σ x)) = ((a σ)⁻¹) (m.symm (r x)) :=
    act σ x
  constructor
  · intro ha x
    rw [← reduceTowerThree_kernel ℤ_[3] (primary 3 A.Points), map_sub, sub_eq_zero]
    apply m.symm.injective
    have hx := step x
    rw [ha, inv_one] at hx
    exact hx
  · intro fixed
    suffices hi : (a σ)⁻¹ = 1 from inv_eq_one.mp hi
    apply LinearEquiv.ext
    intro v
    obtain ⟨x, hx⟩ := geoTowerThreeSurj A h (m v)
    have hv : m.symm (r x) = v := (congrArg m.symm hx).trans (m.symm_apply_apply v)
    have eq : r (primaryGaloisRep A 3 σ x) = r x := by
      rw [← sub_eq_zero, ← map_sub]
      exact (reduceTowerThree_kernel ℤ_[3] (primary 3 A.Points) _).mpr (fixed x)
    have he := step x
    rw [eq, hv] at he
    exact he.symm

end Q473Plus.Cad.Fiber7
