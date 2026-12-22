import Q473Plus.Effect.ChartFixedBase
import Q473Plus.Effect.ChartFixedCoordinates
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes
variable {k Ω I J : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem chart_stabilizer_coordinates (y : I → Ω) (z : J → Ω)
    (stabilizer : ∀ σ : Ω ≃ₐ[k] Ω, (∀ i, σ (y i) = y i) ↔ ∀ j, σ (z j) = z j) :
    IntermediateField.adjoin k (Set.range y) = IntermediateField.adjoin k (Set.range z) := by
  apply chart_fixed_coordinates _ y z stabilizer
  intro E x h
  obtain ⟨a,ha⟩ := Query.chart_fixed_base (k := E) x h
  rw [← ha]
  exact a.property

theorem chart_stabilizer_model [CharZero k] {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (y : I → Ω) (z : Fin n → Ω)
    (stabilizer : ∀ σ : Ω ≃ₐ[k] Ω, (∀ i, σ (y i) = y i) ↔ ∀ j, σ (z j) = z j)
    (models : ¬ Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range z)) →
      canonicalModel k (IntermediateField.adjoin k (Set.range z)))
    (f : K →ₐ[k] Ω) (W : IntermediateField k K)
    (eq : W.map f = IntermediateField.adjoin k (Set.range y)) :
    GeneralType k W :=
  model_coordinate_field z models f W (eq.trans (chart_stabilizer_coordinates y z stabilizer))

end Q473Plus.Effect.Atlas

