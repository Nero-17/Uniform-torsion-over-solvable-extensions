import CadEvaluationResidue1113

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem residue_coefficients1113 {g d : ℕ} (i : Member g d)
    {k : Type} [Field k] [NumberField k]
    {A : Type} [CommRing A] [Algebra ℚ A] (coeff : k →ₐ[ℚ] A)
    (v : A →ₐ[ℚ] i.K) :
    ∃ j : k →ₐ[ℚ] evaluationResidue1113 v,
      Function.Injective j ∧
      (∀ a, (j a : i.K) = v (coeff a)) ∧
      (∀ a, evaluationToResidue1113 v (coeff a) = j a) ∧
      Module.finrank ℚ k ≤ Module.finrank ℚ (evaluationResidue1113 v) ∧
      Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
      Module.finrank (evaluationResidue1113 v) i.K ≤ d := by
  let j := (evaluationToResidue1113 v).comp coeff
  obtain ⟨_, _, _, h₁, h₂⟩ := evaluation_member_degree1113 i v
  refine ⟨j, j.injective, fun _ => rfl, fun _ => rfl, ?_, h₁, h₂⟩
  exact LinearMap.finrank_le_finrank_of_injective (show Function.Injective j.toLinearMap from j.injective)

end Q473Plus.Cad
