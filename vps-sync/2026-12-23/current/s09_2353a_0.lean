import Q473.Fields.Assembly

namespace Q473.CE74.Paper2353

open Q473.Fields

theorem finite_subextension (K : Type*) [Field K] [CharZero K] (h : ℕ)
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (he : E ≤ IntermediateField.fixedField
      (Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h).topologicalClosure) :
    ∃ L : IntermediateField K (AlgebraicClosure K), E ≤ L ∧
      FiniteDimensional K L ∧ IsGalois K L ∧
      Subgroup.derivedSeries (L ≃ₐ[K] L) h = ⊥ ∧ L ≤ solvableClosure K := by
  let D := Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h
  letI : D.Normal := Subgroup.derivedSeries_normal _ h
  let L := IntermediateField.normalClosure K E (AlgebraicClosure K)
  letI : FiniteDimensional K L := normalClosure.is_finiteDimensional K E _
  letI : IsGalois K L := IsGalois.normalClosure K E _
  have heD : E ≤ IntermediateField.fixedField D := by
    rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact le_trans (show D ≤ D.topologicalClosure from fun _ hx => subset_closure hx)
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp he)
  have hl : L ≤ IntermediateField.fixedField D :=
    IntermediateField.normalClosure_le_iff_of_normal.mpr heD
  have hd : D ≤ L.fixingSubgroup :=
    (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp hl
  have hb : Subgroup.derivedSeries (L ≃ₐ[K] L) h = ⊥ :=
    derivedSeries_eq_bot_of_le_fixingSubgroup L hd
  exact ⟨L, IntermediateField.le_normalClosure E, inferInstance, inferInstance, hb,
    (le_solvableLayer K L hb).trans (solvableLayer_le_solvableClosure K h)⟩

end Q473.CE74.Paper2353
