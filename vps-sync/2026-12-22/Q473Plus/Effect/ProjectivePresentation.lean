import Q473Plus.Effect.ExplicitChart
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

theorem projective_presentation {l : ℕ} (e : Fin l ≃ live g) (j : live g)
    (s : Γ(X,projectiveOpen g j)) [Nonempty (X.basicOpen s)] :
    letI := baseField π
    letI : Nonempty (projectiveOpen g j) := j.property
    letI := (baseRing π (projectiveOpen g j)).toAlgebra
    let A := imageRing π (X.basicOpen s)
    ∃ y : Fin (l+1) → A, (y 0 : X.functionField) = (imageEquiv π _ s : X.functionField)⁻¹ ∧
      (∀ i : Fin l, (y i.succ : X.functionField) =
        (pivots g j : X.functionField) / (pivots g (e i) : X.functionField)) ∧
      Algebra.adjoin K (Set.range y) = ⊤ ∧
      ∃ eqs : List (Atlas.Formula K (Fin (l+1))), relations y eqs := by
  letI := baseField π
  letI : Nonempty (projectiveOpen g j) := j.property
  letI := (baseRing π (projectiveOpen g j)).toAlgebra
  let x := fun i : live g => (pivots g j : X.functionField) / (pivots g i : X.functionField)
  have coord : imageRing π (projectiveOpen g j) = Algebra.adjoin K (Set.range (x ∘ e)) := by
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
    exact projective_image π g j
  obtain ⟨y,hy,gen⟩ := explicit_chart _ _ _ _ coord
    (image_basic_eq π _ (projective_affine g π j) s)
  exact ⟨y,hy 0,fun i => by simpa [x] using hy i.succ,gen,finite_relations y⟩
end
end Q473Plus.Effect.Payload
