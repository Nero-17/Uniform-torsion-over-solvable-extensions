import Q473Plus.Effect.RatioDimension
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

include norm in
theorem maximal_dimension_inputs [Finite J] (cover : iSup U = ⊤) {d l : ℕ} (i : J)
    (dim : topologicalKrullDim X = d) (hd : 0 < d)
    (trdeg : letI := baseField π
             Algebra.trdeg K X.functionField = d)
    (finite : ∀ M : X.Modules, isLineModule M →
      letI := globalScalars π M
      FiniteDimensional K Γ(M,⊤))
    (general : ratioDimension π D = d)
    (h : J → X.functionFieldˣ) (H : Fin l → X.functionField)
    (pivot : ∀ k, ∃ q, H q = (h k : X.functionField)⁻¹)
    (aff : ∀ k, IsAffineOpen (U k)) [∀ k, IsIntegrallyClosed Γ(X,U k)] :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    bigLine π D ∧ ∃ a : ℕ, 0 < a ∧ ∃ y ∈ chartSpace A h t (-1,a), y ≠ 0 := by
  letI := baseField π
  have system := system_of_full_image π D (U i) (hp i) (f i) hd trdeg
    (full_of_sup π D hd general)
  exact system_inputs π D U f hp t norm cover i dim hd trdeg finite system h H pivot aff
end
end Q473Plus.Effect.Payload
