import Q473Plus.Effect.ExtractRatios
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

def genericallyFiniteSystem : Prop :=
  letI := baseField π
  ∃ m : ℕ, 0 < m ∧ ∃ s : Γ(linePower D m,⊤), s ≠ 0 ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin K (sectionRatios (linePower D m) s))
      X.functionField

include norm in
theorem system_inputs [Finite J] (cover : iSup U = ⊤) {d l : ℕ} (i : J)
    (dim : topologicalKrullDim X = d) (hd : 0 < d)
    (trdeg : letI := baseField π
             Algebra.trdeg K X.functionField = d)
    (finite : ∀ M : X.Modules, isLineModule M →
      letI := globalScalars π M
      FiniteDimensional K Γ(M,⊤))
    (system : genericallyFiniteSystem π D)
    (h : J → X.functionFieldˣ) (H : Fin l → X.functionField)
    (pivot : ∀ k, ∃ q, H q = (h k : X.functionField)⁻¹)
    (aff : ∀ k, IsAffineOpen (U k)) [∀ k, IsIntegrallyClosed Γ(X,U k)] :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    bigLine π D ∧ ∃ a : ℕ, 0 < a ∧ ∃ y ∈ chartSpace A h t (-1,a), y ≠ 0 := by
  letI := baseField π
  obtain ⟨m,hm,s,nz,alg⟩ := system
  obtain ⟨z,w,hz,ratio⟩ := extract_sections π _ s trdeg alg
  exact ratio_inputs π D U f hp t norm cover i dim hd hm finite s nz w z ratio h H pivot aff hz
end
end Q473Plus.Effect.Payload
