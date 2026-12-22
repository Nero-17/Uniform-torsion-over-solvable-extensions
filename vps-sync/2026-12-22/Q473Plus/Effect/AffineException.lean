import Q473Plus.Effect.AffineRelations
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem affine_exception [Encodable K] (e : Fin n ≃ I)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules)
    (canonical : fixedCanonical π D) (empty : emptyLogReference π)
    (solvers : uniformLogReference)
    (E : Fin n → List (Atlas.Formula K (Fin n)))
    (rel : ∀ i : live g, letI := (baseRing π (projectiveOpen g i)).toAlgebra
                       relations (fun j => allRatio g (e j) i) (E (e.symm i.val)))
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
          ∑ w, C w * ∏ a, v (w a) = 0) ∧
      ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
        ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  exact canonical_exception π g e b₀ D canonical.1 canonical empty (uniformLogMachine solvers)
    E (fun i => (affine_relations π g e i _).mpr (rel i)) refs hd dimension general ext
end
end Q473Plus.Effect.Payload
