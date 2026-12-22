import SearchLift21Integral

namespace Q473Plus.Effect.FiniteProof.Lift19
open IntermediateField Q473Plus.Effect.RelativeConstants

theorem scaled21 {R K L : Type} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [CharZero K] [Algebra.EssFiniteType K L] :
    ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧ IsIntegral R z.val := by
  obtain ⟨_,_,_,z,hz,_⟩ := relative_constants_primitive K L
  obtain ⟨a,ha,hi⟩ := integralMultiple21 (R := R) (K := K) z.val z.property
  let b := algebraMap R K a
  have hb : b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
  refine ⟨b • z, ?_, ?_⟩
  · apply top_unique
    rw [← hz, adjoin_simple_le_iff]
    have h : b⁻¹ • (b • z) ∈ K⟮b • z⟯ :=
      (K⟮b • z⟯).toSubalgebra.toSubmodule.smul_mem b⁻¹ (mem_adjoin_simple_self K (b • z))
    simpa only [inv_smul_smul₀ hb] using h
  · rw [IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def] at hi
    exact hi

#print axioms scaled21
end Q473Plus.Effect.FiniteProof.Lift19
