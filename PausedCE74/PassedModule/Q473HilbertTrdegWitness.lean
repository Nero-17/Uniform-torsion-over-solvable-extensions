import Q473HilbertTrdegAffineFlag
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas
set_option backward.isDefEq.respectTransparency false

theorem hilbertTrdegWitness473 {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (U : X.Opens) [Nonempty U] (au : IsAffineOpen U) {d : ℕ}
    (lower : letI := baseField p
             (d : Cardinal) ≤ Algebra.trdeg K X.functionField) :
    ∃ (W : Scheme.{0}) (j : W ⟶ X), IsOpenImmersion j ∧ Nonempty W ∧
      ∃ R : CommRingCat.{0}, Nonempty (W ≅ Spec R) ∧
        (d : WithBot ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨hdim, _⟩ := hilbertTrdegAffineFlag473 p U au lower
  refine ⟨(U : Scheme), U.ι, inferInstance, ?_, Γ(X, U), ⟨au.isoSpec⟩, hdim⟩
  change Nonempty U
  infer_instance

#print axioms hilbertTrdegWitness473
end Q473Plus.Effect.Payload
