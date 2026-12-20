import Q473Plus.Effect.ComplexCut

namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes

set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem splitFibreAt {K : Type} [Field K] (A : GeometricFamily K)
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
      ∃ d : ℕ, ∃ F : Fin d → IntermediateField ℂ X.functionField,
        (∀ j, GeneralType ℂ (F j)) ∧ iSup F = ⊤) : A.FibreAt ℂ := by
  intro b X _ t _ _ I _ g _ U _ i eq _ dim hd hdim
  letI := baseField t
  obtain ⟨d,F,gt,gen⟩ := split b t g U i eq dim hd hdim
  have sep : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from t]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace t
  let C := X.affineCover.finiteSubcover
  have aff (j : C.I₀) : IsAffineOpen (C.f j).opensRange := by
    have : IsAffine (C.X j) := by
      unfold C
      erw [X.affineCover.finiteSubcover_X j]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  refine product_ratio_on_model t refs (projective_fin t g)
    (fun j => (C.f j).opensRange) aff C.iSup_opensRange (schnell t g)
    (tensor_frames t) hd hdim F gt gen
#print axioms splitFibreAt
end Q473Plus.Effect.Degree
