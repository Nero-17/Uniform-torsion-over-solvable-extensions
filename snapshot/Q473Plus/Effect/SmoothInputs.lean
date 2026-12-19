import Q473Plus.Effect.MaximalDimensionInputs
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section

/-- External specializations. Stacks 0A21, 02O6 (degree zero for a line bundle),
04QM and 033L. These are parameters, not declarations of axioms. -/
structure SchemeReferences : Prop where
  dimension : ∀ {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π] (d : ℕ),
    topologicalKrullDim X = d → letI := baseField π
                                Algebra.trdeg K X.functionField = d
  sections : ∀ {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) [IsProper π] (M : X.Modules),
    isLineModule M → letI := globalScalars π M
                     FiniteDimensional K Γ(M,⊤)
  regular : ∀ {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (x : X),
    IsRegularLocalRing (X.presheaf.stalk x)
  normal : ∀ {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (V : X.Opens) [Nonempty V],
    IsAffineOpen V → IsIntegrallyClosed Γ(X,V)

variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

include norm in
theorem smooth_inputs (refs : SchemeReferences) [Smooth π] [IsProper π]
    [Finite J] (cover : iSup U = ⊤) {d l : ℕ} (i : J)
    (dim : topologicalKrullDim X = d) (hd : 0 < d) (general : ratioDimension π D = d)
    (h : J → X.functionFieldˣ) (H : Fin l → X.functionField)
    (pivot : ∀ k, ∃ q, H q = (h k : X.functionField)⁻¹)
    (aff : ∀ k, IsAffineOpen (U k)) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    bigLine π D ∧ (∃ a : ℕ, 0 < a ∧ ∃ y ∈ chartSpace A h t (-1,a), y ≠ 0) ∧
    (∀ k, IsIntegrallyClosed (A k)) ∧ (∀ k, IsFractionRing (A k) X.functionField) ∧
    ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
      ∃ y, p y = x ∧ crossing (idealStalk ((⊤ : X.IdealSheafData).comap p) y) := by
  letI := baseField π
  letI : ∀ k, IsIntegrallyClosed Γ(X,U k) := fun k => refs.normal π _ (aff k)
  obtain ⟨big,aux⟩ := maximal_dimension_inputs π D U f hp t norm cover i dim hd
    (refs.dimension π d dim) (refs.sections π) general h H pivot aff
  exact ⟨big,aux,fun k => image_normal π _,fun k => image_fraction π _ (aff k),
    empty_nc (refs.regular π)⟩
end
end Q473Plus.Effect.Payload
