import Q473Plus.Effect.ProjectivePresentation
import Q473Plus.Effect.ChartEnumeration

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {I K : Type} [Fintype I] [Field K] [Encodable K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

theorem refined_chart_enum {l : ℕ} (e : Fin l ≃ live g) (j : live g)
    (s : Γ(X,projectiveOpen g j)) [Nonempty (X.basicOpen s)] :
    letI := baseField π
    letI : Nonempty (projectiveOpen g j) := j.property
    letI := (baseRing π (projectiveOpen g j)).toAlgebra
    let A := imageRing π (X.basicOpen s)
    ∃ y : Fin (l+1) → A, (y 0 : X.functionField) = (imageEquiv π _ s : X.functionField)⁻¹ ∧
      (∀ i : Fin l, (y i.succ : X.functionField) =
        (pivots g j : X.functionField) / (pivots g (e i) : X.functionField)) ∧
      Function.Surjective (chartEnum (K := K) y) ∧
      ∃ eqs : List (Atlas.Formula K (Fin (l+1))), relations y eqs := by
  letI := baseField π
  letI : Nonempty (projectiveOpen g j) := j.property
  letI := (baseRing π (projectiveOpen g j)).toAlgebra
  obtain ⟨y,h0,hi,gen,rels⟩ := projective_presentation π g e j s
  exact ⟨y,h0,hi,chartEnum_onto y gen,rels⟩

end Q473Plus.Effect.Payload
