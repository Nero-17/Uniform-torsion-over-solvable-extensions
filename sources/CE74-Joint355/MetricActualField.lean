import MetricFixedDegree
import MetricMarkedArithmetic
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] [NumberField K] (X : AbelianVariety K) (N : ℕ)

theorem metric_actual_field [Finite ↥(division X.Points N)]
    (h : ∀ x : ↥(division X.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val}) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      L.fixingSubgroup = (metricLevelStabilizer X N :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) ∧
      Module.finrank K L ≤ Nat.card ↥(division X.Points N) ^ Nat.card ↥(division X.Points N) := by
  let J : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := metricLevelStabilizer X N
  have ho : IsOpen (J : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
    have eq : (metricLevelStabilizer X N : Set (Field.absoluteGaloisGroup K)) =
        ⋂ x : ↥(division X.Points N), {a : Field.absoluteGaloisGroup K | a • x.val = x.val} := by
      ext a
      rw [Set.mem_iInter]; rfl
    change IsOpen (metricLevelStabilizer X N : Set (Field.absoluteGaloisGroup K))
    rw [eq]
    exact isOpen_iInter_of_finite h
  let Γ : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨J, J.isClosed_of_isOpen ho⟩
  refine ⟨IntermediateField.fixedField J, metric_fixed_finite Γ ho,
    InfiniteGalois.fixingSubgroup_fixedField Γ, ?_⟩
  exact (metric_fixed_degree Γ).le.trans (metric_level_index X N).2

#print axioms metric_actual_field
end Q473Plus.Effect.RankTables

