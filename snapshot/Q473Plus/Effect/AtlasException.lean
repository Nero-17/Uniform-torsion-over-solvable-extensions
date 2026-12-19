import Q473Plus.Effect.GeometricException
import Q473Plus.Effect.PowerIso
import Q473Plus.Effect.SectionRatioIso
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {K I : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K))

theorem ratioDimension_iso {D E : X.Modules} (e : D ≅ E) :
    ratioDimension π D = ratioDimension π E := by
  let _ := baseField π
  unfold ratioDimension
  apply congrArg iSup
  funext n
  rw [allSectionRatios_iso (linePowerIso e (n+1))]

variable [NumberField K] [Fintype I] {n : ℕ}
  (g : X ⟶ projective I) [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

theorem canonical_atlas_general {dim : ℕ}
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim)
    (empty : emptyLogReference π) :
    ∃ (J : Type) (_ : Finite J) (U : J → X.Opens) (a : Transitions U),
      iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧ (∀ i, ∃ j, U i ≤ projectiveOpen g j) ∧
      fixedCanonical π a.line ∧ ratioDimension π a.line = dim := by
  obtain ⟨D,can,h⟩ := general
  obtain ⟨J,fin,U,a,cov,aff,sub,ha⟩ := projective_canonical_atlas π g D can
  obtain ⟨left⟩ := fixedLog_iso π empty a.line ha
  obtain ⟨right⟩ := fixedLog_iso π empty D can
  exact ⟨J,fin,U,a,cov,aff,sub,ha,(ratioDimension_iso π (left.symm ≪≫ right)).trans h⟩

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem atlas_exception (e : Fin n ≃ I) (empty : emptyLogReference π)
    (solvers : primeSolverReference) (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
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
  obtain ⟨J,fin,U,a,_,_,_,can,h⟩ := canonical_atlas_general π g general empty
  exact geometric_exception π g e a.line can empty solvers refs hd dimension h ext

include g in
theorem atlas_nondense (empty : emptyLogReference π)
    (solvers : primeSolverReference) (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  obtain ⟨_,_,_,_,h⟩ := atlas_exception π g (Fintype.equivFin I).symm empty solvers refs
    hd dimension general ext
  exact h
end
end Q473Plus.Effect.Payload
