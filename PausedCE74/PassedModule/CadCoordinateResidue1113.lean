import CadEvaluationResidue1113

namespace Q473Plus.Cad
open MvPolynomial

variable {ι : Type*} {L : Type} [Field L] [NumberField L]

theorem coordinate_residue1113 (x : ι → L) :
    evaluationResidue1113 (aeval (R := ℚ) x) =
      IntermediateField.adjoin ℚ (Set.range x) := by
  apply le_antisymm
  · change (aeval (R := ℚ) x).range ≤
      (IntermediateField.adjoin ℚ (Set.range x)).toSubalgebra
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ (Set.range x))
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, by simp⟩

set_option maxHeartbeats 1200000 in
theorem coordinate_contraction1113 (x : ι → L) {d : ℕ}
    (hd : Module.finrank ℚ L ≤ d) :
    ∃ u : MvPolynomial ι ℚ →+* ↥(IntermediateField.adjoin ℚ (Set.range x)),
      Function.Surjective u ∧
      RingHom.ker u = RingHom.ker (aeval (R := ℚ) x).toRingHom ∧
      (∀ i, (u (X i) : L) = x i) ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range x)) L ≤ d := by
  rw [← coordinate_residue1113 x]
  let v := aeval (R := ℚ) x
  have ht := Module.finrank_mul_finrank ℚ ↥(evaluationResidue1113 v) L
  refine ⟨(evaluationToResidue1113 v).toRingHom, evaluation_surjective1113 v,
    (cad_ker_comp_field25 (evaluationToResidue1113 v).toRingHom
      (evaluationResidue1113 v).val.toRingHom).symm, ?_, ?_, ?_⟩
  · intro i
    change aeval (R := ℚ) x (X i) = x i
    simp
  · exact (Nat.le_mul_of_pos_right _ (Module.finrank_pos (R := ↥(evaluationResidue1113 v))
      (M := L))).trans (ht.le.trans hd)
  · exact (Nat.le_mul_of_pos_left _ (Module.finrank_pos (R := ℚ)
      (M := ↥(evaluationResidue1113 v)))).trans (ht.le.trans hd)

end Q473Plus.Cad
