import Mathlib

namespace Q473.Division

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A smaller kernel gives a larger field of definition. -/
theorem fixedField_le_of_ker_le {D E : Type*} [Monoid D] [Monoid E]
    {ρ : (L ≃ₐ[K] L) →* D} {χ : (L ≃ₐ[K] L) →* E}
    (h : ρ.ker ≤ χ.ker) : fixedField χ.ker ≤ fixedField ρ.ker :=
  IntermediateField.fixedField_le h

theorem fixedField_le_of_iInf_ker_le
    {ι κ : Type*} {D : ι → Type*} {E : κ → Type*}
    [∀ i, Monoid (D i)] [∀ j, Monoid (E j)]
    {ρ : ∀ i, (L ≃ₐ[K] L) →* D i} {χ : ∀ j, (L ≃ₐ[K] L) →* E j}
    (h : (⨅ i, (ρ i).ker) ≤ ⨅ j, (χ j).ker) :
    fixedField (⨅ j, (χ j).ker) ≤ fixedField (⨅ i, (ρ i).ker) :=
  IntermediateField.fixedField_le h

variable [IsGalois K L]

theorem fixingSubgroup_fixedField_of_isClosed (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsClosed (H : Set (L ≃ₐ[K] L))) :
    (fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup (L ≃ₐ[K] L))

/-- The compositum of all the level fields is the fixed field of the
intersection, even for an infinite family of closed subgroups. -/
theorem fixedField_iInf_of_isClosed {ι : Type*} (H : ι → Subgroup (L ≃ₐ[K] L))
    (hH : ∀ i, IsClosed (H i : Set (L ≃ₐ[K] L))) :
    fixedField (⨅ i, H i) = ⨆ i, fixedField (H i) := by
  apply le_antisymm
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ i, fixedField (H i))]
    apply IntermediateField.fixedField_le
    refine le_iInf fun i => ?_
    exact (IntermediateField.fixingSubgroup_le
      (le_iSup (fun j => fixedField (H j)) i)).trans
      (fixingSubgroup_fixedField_of_isClosed (H i) (hH i)).le
  · exact iSup_le fun i => IntermediateField.fixedField_le (iInf_le H i)

theorem fixedField_iInf_ker {ι : Type*} {D : ι → Type*} [∀ i, Monoid (D i)]
    (ρ : ∀ i, (L ≃ₐ[K] L) →* D i)
    (hρ : ∀ i, IsClosed ((ρ i).ker : Set (L ≃ₐ[K] L))) :
    fixedField (⨅ i, (ρ i).ker) = ⨆ i, fixedField (ρ i).ker :=
  fixedField_iInf_of_isClosed (fun i => (ρ i).ker) hρ

/-- The natural-number index and finrank both take the value zero in
the infinite-index case. -/
theorem index_eq_finrank_fixedField (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsClosed (H : Set (L ≃ₐ[K] L))) :
    H.index = Module.finrank K (fixedField H) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    fixingSubgroup_fixedField_of_isClosed H hH]

theorem finiteDimensional_fixedField_of_finiteIndex (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsClosed (H : Set (L ≃ₐ[K] L))) (hindex : H.FiniteIndex) :
    FiniteDimensional K (fixedField H) := by
  by_contra hinf
  exact hindex.index_ne_zero
    ((index_eq_finrank_fixedField H hH).trans (Module.finrank_of_not_finite hinf))

end Q473.Division
