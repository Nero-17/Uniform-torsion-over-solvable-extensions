import Mathlib
import Q473Plus.Effect.AllChartGenerates
import Q473Plus.Effect.ImageRing

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem geo_chart_2832 {K I : Type} [Field K] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)] (j : live g) :
    let U := projectiveOpen g j
    letI : Nonempty U := j.property
    letI := (baseRing π U).toAlgebra
    letI := baseField π
    Algebra.adjoin K (Set.range fun i : I => g.app (coordOpen j.val)
      (coordRatio i j.val)) = ⊤ ∧
    ∃ e : FractionRing Γ(X,U) ≃ₐ[K] X.functionField,
      ∀ a : Γ(X,U), e (algebraMap Γ(X,U) (FractionRing Γ(X,U)) a) =
        X.germToFunctionField U a := by
  let U := projectiveOpen g j
  letI : Nonempty U := j.property
  letI := (baseRing π U).toAlgebra
  letI := baseField π
  have hU : IsAffineOpen U := projective_affine g π j
  letI : IsFractionRing Γ(X,U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  letI : IsScalarTower K Γ(X,U) X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun r => (base_germ π U r).symm)
  let e := IsLocalization.algEquiv (nonZeroDivisors Γ(X,U))
    (FractionRing Γ(X,U)) X.functionField
  refine ⟨all_chart_generates π g (Equiv.refl I) j.val, e.restrictScalars K, ?_⟩
  intro a
  exact e.commutes a

end Q473Plus.Effect.Payload
