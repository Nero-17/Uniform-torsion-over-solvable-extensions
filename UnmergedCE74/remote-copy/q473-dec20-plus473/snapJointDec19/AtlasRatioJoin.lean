import Q473Plus.Effect.ComplexCut

namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes

set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

/-- Apply the one-factor case on the given target itself. -/
theorem atlas_target_ratio {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of k))
    [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift t g)] (refs : SchemeReferences)
    (schnell : schnellOnModel t) {dim : ℕ} (hd : 0 < dim)
    (hdim : topologicalKrullDim X = dim)
    (gt : letI := baseField t
          GeneralType k X.functionField) :
    ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim := by
  letI := baseField t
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
    (fun j => (C.f j).opensRange) aff C.iSup_opensRange schnell
    (tensor_frames t) hd hdim (fun _ : Fin 1 => ⊤) ?_ ?_
  · intro _
    exact Atlas.general_type_equiv
      (IntermediateField.topEquiv : (⊤ : IntermediateField k X.functionField) ≃ₐ[k]
        X.functionField).symm gt
  · exact top_unique (le_iSup (fun _ : Fin 1 => (⊤ : IntermediateField k X.functionField)) 0)

#print axioms atlas_target_ratio
end Q473Plus.Effect.Degree
