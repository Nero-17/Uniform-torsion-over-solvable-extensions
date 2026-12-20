import DegreeConstantProjections

namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes

set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem splitFibreByCoordinates {K : Type} [Field K] (A : GeometricFamily K)
    (refs : SchemeReferences)
    (schnell : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (split : ∀ (b : Spec (CommRingCat.of ℂ) ⟶ A.B)
      {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)] (U : X.Opens) [Nonempty U]
      (i : U.toScheme ⟶ A.X) (eq : i ≫ A.π = (U.ι ≫ t) ≫ b)
      [IsImmersion (pullback.lift i (U.ι ≫ t) eq)] (n : ℕ), 0 < n →
      topologicalKrullDim X = n →
      letI := baseField t
      ∃ (J : Type) (_ : Finite J) (ι : Type) (p : ι → J) (x : ι → X.functionField),
        IntermediateField.adjoin ℂ (Set.range x) = ⊤ ∧
        ∀ j, let F := IntermediateField.adjoin ℂ (x '' {a | p a = j})
             F ≠ ⊥ → GeneralType ℂ F) : A.FibreAt ℂ := by
  classical
  apply splitFibreWithConstantProjections A refs schnell
  intro b X _ t _ _ I _ g _ U _ i eq _ dim hd hdim
  letI := baseField t
  obtain ⟨J, hJ, ι, p, x, hx, gt⟩ := split b t g U i eq dim hd hdim
  let F := fun j => IntermediateField.adjoin ℂ (x '' {a | p a = j})
  refine ⟨J, hJ, F, ?_, top_unique ?_⟩
  · intro j
    by_cases h : F j = ⊥
    · exact Or.inl h
    · exact Or.inr (gt j h)
  · rw [← hx]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a, rfl⟩
    have ha : x a ∈ F (p a) := IntermediateField.subset_adjoin ℂ _ ⟨a, rfl, rfl⟩
    exact (le_iSup F (p a)) ha
#print axioms splitFibreByCoordinates
end Q473Plus.Effect.Degree
