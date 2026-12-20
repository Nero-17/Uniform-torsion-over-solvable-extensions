import MetricLevelIndex
import Mathlib.FieldTheory.Galois.Infinite
namespace Q473Plus.Effect.RankTables
theorem metric_fixed_degree {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGalois K L]
    (Γ : ClosedSubgroup (L ≃ₐ[K] L)) :
    Module.finrank K ↥(IntermediateField.fixedField Γ.toSubgroup) =
      Γ.toSubgroup.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index L,
    InfiniteGalois.fixingSubgroup_fixedField Γ]

theorem metric_fixed_finite {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGalois K L]
    (Γ : ClosedSubgroup (L ≃ₐ[K] L))
    (ho : IsOpen (Γ.toSubgroup : Set (L ≃ₐ[K] L))) :
    FiniteDimensional K ↥(IntermediateField.fixedField Γ.toSubgroup) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [InfiniteGalois.fixingSubgroup_fixedField Γ]
  exact ho
end Q473Plus.Effect.RankTables
