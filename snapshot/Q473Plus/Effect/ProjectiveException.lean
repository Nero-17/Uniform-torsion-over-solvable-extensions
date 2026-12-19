import Q473Plus.Effect.CodedAllPatchException
import Q473Plus.Effect.ProjectiveRelations
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
variable {X : Scheme.{0}} [IsIntegral X] {K I : Type} [Field K] [NumberField K]
  [Fintype I] {n : ℕ} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [Smooth π] [IsProper π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxSize 1800 in
theorem projective_exception {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq I] [Encodable K]
    (e : Fin n ≃ I) {q : ℕ} (b : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (E : List (Formula K (Fin n)))
    (hom : ∀ p ∈ E, ∃ d, (p.poly id).IsHomogeneous d)
    (red : (equationIdeal E).IsRadical)
    (points : ∀ y : Fin n → Ω, y ≠ 0 →
      ((∀ p ∈ E, chartExpression y p = 0) ↔ ∃ u : Spec (CommRingCat.of Ω) ⟶ X,
        u ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
        hasCoordinates (u ≫ g) (y ∘ e.symm)))
    (empty : emptyLogReference π) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
          ∑ w, C w * ∏ a, v (w a) = 0) ∧
      ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
        ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  exact coded_all_patch_exception π g e b (normalizedPatches E)
    (projective_relations π g e E hom red points) empty solvers citations hd dimension general ext
end Q473Plus.Effect.Payload
