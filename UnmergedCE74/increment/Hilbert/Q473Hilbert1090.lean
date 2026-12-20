import DegreeCoordinateBlocks

namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes

set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem splitFibreByNonconstantEntries {K : Type} [Field K] (A : GeometricFamily K)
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
      ∃ (e : ℕ) (ι : Type) (y : Fin e → ι → X.functionField),
        IntermediateField.adjoin ℂ (Set.range (fun a : Fin e × ι => y a.1 a.2)) = ⊤ ∧
        ∀ j, (∃ a, y j a ∉ (⊥ : IntermediateField ℂ X.functionField)) →
          GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range (y j)))) : A.FibreAt ℂ := by
  classical
  apply splitFibreByCoordinates A refs schnell
  intro b X _ t _ _ I _ g _ U _ i eq _ dim hd hdim
  letI := baseField t
  obtain ⟨e, ι, y, gen, gt⟩ := split b t g U i eq dim hd hdim
  refine ⟨Fin e, inferInstance, Fin e × ι, Prod.fst, fun a => y a.1 a.2, gen, ?_⟩
  intro j
  have block : (fun a : Fin e × ι => y a.1 a.2) '' {a | a.1 = j} = Set.range (y j) := by
    ext z
    constructor
    · rintro ⟨⟨k, a⟩, hk, rfl⟩
      change k = j at hk
      subst k
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(j, a), rfl, rfl⟩
  change IntermediateField.adjoin ℂ ((fun a : Fin e × ι => y a.1 a.2) '' {a | a.1 = j}) ≠ ⊥ → GeneralType ℂ (IntermediateField.adjoin ℂ ((fun a : Fin e × ι => y a.1 a.2) '' {a | a.1 = j}))
  rw [block]
  intro h
  apply gt j
  by_contra hnone
  apply h
  apply bot_unique
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact Classical.byContradiction fun ha => hnone ⟨a, ha⟩

#print axioms splitFibreByNonconstantEntries
end Q473Plus.Effect.Degree
