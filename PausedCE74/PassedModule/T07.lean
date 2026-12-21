import TateGeo106

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

theorem t07_variable_pairing {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation)
    {G : Type} [CommGroup G]
    (e : threePoints ↥(primary 3 A.Points) →+ threePoints ↥(primary 3 A.Points) →+ Additive G)
    (act : Field.absoluteGaloisGroup K → Additive G → Additive G)
    (he : ∀ σ x y, e (geometricThreeRep A σ x) (geometricThreeRep A σ y) =
      act σ (e x y)) :
    letI := threeModule ↥(primary 3 A.Points)
    let m := actualThreeMarking A analytic
    ∃ a : Field.absoluteGaloisGroup K → (Standard A.dim ≃ₗ[ZMod 3] Standard A.dim),
      (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ x y, e (m ((a σ)⁻¹ x)) (m ((a σ)⁻¹ y)) = act σ (e (m x) (m y))) ∧
      (Function.Injective e ↔ Function.Injective
        (fun x : Standard A.dim => fun y : Standard A.dim => e (m x) (m y))) := by
  letI := threeModule ↥(primary 3 A.Points)
  let m := actualThreeMarking A analytic
  obtain ⟨a, _, hm, _, ht⟩ := geo106MarkedFirst A analytic
  refine ⟨a, hm, ?_, ?_⟩
  · intro σ x y
    have h (z : Standard A.dim) : m ((a σ)⁻¹ z) = geometricThreeRep A σ (m z) := by
      apply m.symm.injective
      rw [m.symm_apply_apply]
      exact (congrArg (fun w => (a σ)⁻¹ w) (m.symm_apply_apply z)).symm.trans
        (ht σ (m z)).symm
    exact (congrArg₂ (fun s t => e s t) (h x) (h y)).trans (he σ (m x) (m y))
  · constructor
    · intro hi x y hxy
      apply m.injective
      apply hi
      ext z
      obtain ⟨w, rfl⟩ := m.surjective z
      exact congrFun hxy w
    · intro hi x y hxy
      obtain ⟨v, rfl⟩ := m.surjective x
      obtain ⟨w, rfl⟩ := m.surjective y
      apply congrArg m
      apply hi
      funext z
      exact DFunLike.congr_fun hxy (m z)

end Q473Plus.Cad.LevelThree
