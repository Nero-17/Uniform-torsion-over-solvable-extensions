import ExactJoinLie19Cotangent

namespace Q473Plus.Lie.Grid
open IsLocalRing
variable {A : Type} [CommRing A] [IsLocalRing A]

theorem cotangent_lifts_of_span {ι : Type}
    (J : Ideal A) (v : ι → maximalIdeal A)
    (hv : ∀ i, (v i : A) ∈ J)
    (h : Submodule.span (ResidueField A)
      (Set.range (fun i => (maximalIdeal A).toCotangent (v i))) = ⊤) :
    ∀ z : (maximalIdeal A).Cotangent,
      ∃ y : maximalIdeal A, (y : A) ∈ J ∧
        (maximalIdeal A).toCotangent y = z := by
  intro z
  have hz : z ∈ Submodule.span (ResidueField A)
      (Set.range (fun i => (maximalIdeal A).toCotangent (v i))) := by
    rw [h]
    exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨v i, hv i, rfl⟩
  | zero => exact ⟨0, J.zero_mem, map_zero _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, rfl⟩ := ihx
    obtain ⟨b, hb, rfl⟩ := ihy
    exact ⟨a + b, J.add_mem ha hb, map_add _ _ _⟩
  | smul c x _ ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective c
    refine ⟨r • a, J.smul_mem r ha, ?_⟩
    rw [map_smul, ← hr]
    exact (IsScalarTower.algebraMap_smul
      (ResidueField A) r ((maximalIdeal A).toCotangent a)).symm

end Q473Plus.Lie.Grid
