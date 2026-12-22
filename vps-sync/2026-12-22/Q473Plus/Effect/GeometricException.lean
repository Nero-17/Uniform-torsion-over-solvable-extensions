import Q473Plus.Effect.PrimeException
import Q473Plus.Effect.LogNondensity
import Q473Plus.Effect.CanonicalTransitionAtlas
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

theorem projective_canonical_atlas (D : X.Modules) (can : fixedCanonical π D) :
    ∃ (J : Type) (_ : Finite J) (U : J → X.Opens) (a : Transitions U),
      iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧ (∀ i, ∃ j, U i ≤ projectiveOpen g j) ∧
      fixedCanonical π a.line := by
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from π]
    infer_instance
  obtain ⟨J,fin,U,_,aff,cov,sub,_,_,_,a,canonical,_⟩ := canonical_transition_atlas π
    (projectiveOpen g) (projective_affine g π) (projective_cover g) D can
  exact ⟨J,fin,U,a,cov,aff,sub,canonical⟩

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem geometric_exception (e : Fin n ≃ I)
    (D : X.Modules) (can : fixedCanonical π D) (empty : emptyLogReference π)
    (solvers : primeSolverReference) (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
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
  classical
  have : Countable K := Function.Injective.countable (NumberField.integralBasis K).repr.injective
  let _ : Encodable K := Encodable.ofCountable _
  let B := NumberField.RingOfIntegers.basis K
  let b := B.reindex (Fintype.equivFin _)
  let machine := uniformLogMachine (uniformLogReference_of_prime solvers)
  obtain ⟨iso⟩ := fixedLog_iso π empty D can
  exact log_nondensity π g e b D can.1 machine.solver (fixedLog π ⊤) iso
    (machine.correct π g D) machine.code machine.implements refs hd dimension general ext
end
end Q473Plus.Effect.Payload
