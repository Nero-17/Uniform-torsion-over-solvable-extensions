import MetricFixedDegree
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Q473Plus.Effect.RankTables

theorem metric_image_fixed_field {K L G : Type} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] [Group G]
    (ρ : (L ≃ₐ[K] L) →* G)
    (ho : IsOpen (ρ.ker : Set (L ≃ₐ[K] L))) :
    FiniteDimensional K ↥(IntermediateField.fixedField ρ.ker) ∧
    (IntermediateField.fixedField ρ.ker).fixingSubgroup = ρ.ker ∧
    Module.finrank K ↥(IntermediateField.fixedField ρ.ker) = Nat.card ↥ρ.range ∧
    ∃ e : ((L ≃ₐ[K] L) ⧸ ρ.ker) ≃* ρ.range,
      ∀ σ : L ≃ₐ[K] L, (e (QuotientGroup.mk σ)).val = ρ σ := by
  let Γ : ClosedSubgroup (L ≃ₐ[K] L) := ⟨ρ.ker, ρ.ker.isClosed_of_isOpen ho⟩
  refine ⟨metric_fixed_finite Γ ho, InfiniteGalois.fixingSubgroup_fixedField Γ,
    (metric_fixed_degree Γ).trans ?_, QuotientGroup.quotientKerEquivRange ρ, ?_⟩
  · exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  · intro σ
    rfl

end Q473Plus.Effect.RankTables
