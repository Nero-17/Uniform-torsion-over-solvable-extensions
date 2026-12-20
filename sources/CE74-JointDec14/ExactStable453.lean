import Q473.Fields.Assembly
import Mathlib

namespace Q473.Fields

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- The finite Galois subextensions fixed by a normal subgroup detect its closure
in the Krull topology. -/
theorem topologicalClosure_eq_iInf_fixingSubgroup
    (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal] :
    H.topologicalClosure = ⨅ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (_ : H ≤ L.fixingSubgroup), L.fixingSubgroup := by
  apply le_antisymm
  · refine le_iInf fun L => le_iInf fun _ => le_iInf fun _ => le_iInf fun hL => ?_
    exact H.topologicalClosure_minimal hL (InfiniteGalois.fixingSubgroup_isClosed L)
  · let C : ClosedSubgroup (Ω ≃ₐ[K] Ω) :=
      ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩
    have hC : (IntermediateField.fixedField H.topologicalClosure).fixingSubgroup =
        H.topologicalClosure := InfiniteGalois.fixingSubgroup_fixedField C
    have : H.topologicalClosure.Normal := H.is_normal_topologicalClosure
    intro σ hσ
    rw [← hC]
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    let L := FiniteGaloisIntermediateField.adjoin K ({x} : Set Ω)
    have hL : L.toIntermediateField ≤ IntermediateField.fixedField H.topologicalClosure := by
      unfold L
      rw [FiniteGaloisIntermediateField.adjoin_val,
        IntermediateField.normalClosure_le_iff_of_normal, IntermediateField.adjoin_le_iff]
      exact Set.singleton_subset_iff.mpr hx
    have hH : H ≤ L.toIntermediateField.fixingSubgroup :=
      H.le_topologicalClosure.trans
        ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp hL)
    simp only [Subgroup.mem_iInf] at hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      (hσ L.toIntermediateField L.finiteDimensional L.isGalois hH) x
        (FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x))

end Q473.Fields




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


end Q473.Fields


namespace ExactStable453

open Q473.Fields

theorem closed_derived_image {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (ρ : G →* H) (hc : Continuous ρ) (hs : Function.Surjective ρ) (h : ℕ) :
    ρ '' closure (Subgroup.derivedSeries G h : Set G) =
      closure (Subgroup.derivedSeries H h : Set H) := by
  have he : ρ '' (Subgroup.derivedSeries G h : Set G) =
      (Subgroup.derivedSeries H h : Set H) := by
    exact Set.Subset.antisymm (Subgroup.map_derivedSeries_le_derivedSeries ρ h)
      (Subgroup.derivedSeries_le_map_derivedSeries hs h)
  rw [← he]
  exact Set.Subset.antisymm (image_closure_subset_closure_image hc)
    (closure_minimal (Set.image_mono subset_closure)
      ((isClosed_closure.isCompact.image hc).isClosed))

theorem fixed_layer (K : Type) [Field K] [NumberField K] (h : ℕ) :
    IntermediateField.fixedField
      (Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h).topologicalClosure =
      solvableLayer K h :=
  (solvableLayer_eq_fixedField K h).symm

end ExactStable453

