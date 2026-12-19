import Q473.Division.SimpleProjection
import Q473.Division.SplittingChange
import Q473.Division.ClosedComplete

/-! The decomposition used for the Betti representation also gives
the splitting needed for the descent of CM images. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge Q473.DepthBridge
namespace Q473.Division
open SplittingChange

variable {K : Type} [Field K] [NumberField K]

theorem poincareSplitting_of_factors (A : AbelianVariety K)
    (comparison : ∀ X : AbelianVariety (AlgebraicClosure K), AnalyticUniformisation X)
    (factors : ∀ P : PullbackModel A (geometricSpec K).hom,
      Nonempty (IsogenyFactors A P.variety))
    (simple : SimpleQuasiInverse (AlgebraicClosure K)) : PoincareSplitting A := by
  intro B f hB hrep hf
  obtain ⟨P⟩ := exists_pullback_model A (geometricSpec K).hom
  obtain ⟨s⟩ := factors P
  obtain ⟨g,hg⟩ := represent P f hrep
  have hnz : g.app (CMBasePoint _) ≠ 0 := by
    intro hz
    apply hf
    apply AddMonoidHom.ext
    intro x
    rw [← hg, hz, AddMonoidHom.zero_apply]
    exact map_zero (sections P (𝟙 (geometricSpec K)))
  obtain ⟨n,r,hn,hr⟩ := split_from_projection simple s (comparison B) hB.1 g hnz
  refine ⟨n, maps P g r, hn, AddMonoidHom.ext hg, ?_⟩
  intro x
  change r.app (CMBasePoint _) ((sections P (𝟙 (geometricSpec K))).symm (f x)) = n • x
  rw [← hg]
  exact (congrArg (r.app (CMBasePoint _))
    ((sections P (𝟙 (geometricSpec K))).symm_apply_apply (g.app (CMBasePoint _) x))).trans (hr x)

theorem stableCMImageModel_of_factors (A : AbelianVariety K)
    (comparison : ∀ (L : Type) [Field L] [NumberField L],
      (∀ X : AbelianVariety L, AnalyticUniformisation X) ∧
      ∀ X : AbelianVariety (AlgebraicClosure L), AnalyticUniformisation X)
    (factors : ∀ P : PullbackModel A (geometricSpec K).hom,
      Nonempty (IsogenyFactors A P.variety))
    (simple : SimpleQuasiInverse (AlgebraicClosure K)) : StableCMImageModel A :=
  stableCMImageModel A comparison
    (poincareSplitting_of_factors A (comparison K).2 factors simple)

end Q473.Division

