import Q473.Fields.Assembly
import Q473.Fields.Closure

namespace Q473.Fields

variable (K : Type*) [Field K] [CharZero K]

theorem layer_fixingSubgroup_eq (h : ℕ) :
    (solvableLayer K h).fixingSubgroup =
      (Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h).topologicalClosure := by
  apply le_antisymm
  · rw [topologicalClosure_eq_iInf_fixingSubgroup]
    refine le_iInf fun E => le_iInf fun hf => le_iInf fun hg => le_iInf fun he => ?_
    let _ : FiniteDimensional K E := hf
    let _ : IsGalois K E := hg
    have hle := le_solvableLayer K E (derivedSeries_eq_bot_of_le_fixingSubgroup E he)
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff E σ).mpr fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x (hle hx)
  · exact Subgroup.topologicalClosure_minimal _
      (derivedSeries_le_layer_fixingSubgroup K h)
      (InfiniteGalois.fixingSubgroup_isClosed _)

theorem solvableLayer_eq_fixedField (h : ℕ) :
    solvableLayer K h = IntermediateField.fixedField
      (Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h).topologicalClosure := by
  rw [← layer_fixingSubgroup_eq, InfiniteGalois.fixedField_fixingSubgroup]

theorem solvableLayer_eq_fixedField_derived (h : ℕ) :
    solvableLayer K h = IntermediateField.fixedField
      (Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h) := by
  apply le_antisymm
  · exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
      (derivedSeries_le_layer_fixingSubgroup K h)
  · rw [solvableLayer_eq_fixedField]
    apply (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
    refine Subgroup.topologicalClosure_minimal _ ?_ (InfiniteGalois.fixingSubgroup_isClosed _)
    exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl

theorem mem_solvableLayer_iff (h : ℕ) (x : AlgebraicClosure K) :
    x ∈ solvableLayer K h ↔
      ∀ σ ∈ Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h,
        σ x = x := by
  rw [solvableLayer_eq_fixedField_derived, IntermediateField.mem_fixedField_iff]

end Q473.Fields
