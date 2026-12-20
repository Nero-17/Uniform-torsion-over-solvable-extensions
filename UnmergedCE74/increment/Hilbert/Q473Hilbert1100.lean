import DegreeCoordinateBlocks

namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes

set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem splitFibreByRootRows (e m : ℕ) {K : Type} [Field K] (A : GeometricFamily K)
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
      ∃ x : Fin e → Fin m → X.functionField,
        IntermediateField.adjoin ℂ (Set.range (Function.uncurry x)) = ⊤ ∧
        ∀ j, let F := IntermediateField.adjoin ℂ (Set.range (x j))
             F ≠ ⊥ → GeneralType ℂ F) : A.FibreAt ℂ := by
  classical
  apply splitFibreByCoordinates A refs schnell
  intro b X _ t _ _ I _ g _ U _ i eq _ dim hd hdim
  letI := baseField t
  obtain ⟨x, hx, gt⟩ := split b t g U i eq dim hd hdim
  refine ⟨Fin e, inferInstance, Fin e × Fin m, Prod.fst, Function.uncurry x, hx, ?_⟩
  intro j
  have row : Function.uncurry x '' {a : Fin e × Fin m | a.1 = j} = Set.range (x j) := by
    ext z
    constructor
    · rintro ⟨⟨k, l⟩, hk, rfl⟩
      change k = j at hk
      subst k
      exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨(j, l), rfl, rfl⟩
  rw [row]
  exact gt j

#print axioms splitFibreByRootRows
end Q473Plus.Effect.Degree
