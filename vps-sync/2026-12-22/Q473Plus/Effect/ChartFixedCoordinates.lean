import Q473Plus.Effect.ModelCoordinateField

namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes
variable {k Ω I J : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem chart_coordinates_le_of_fixing
    (fixed : ∀ E : IntermediateField k Ω, ∀ x : Ω,
      (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)
    (y : I → Ω) (z : J → Ω)
    (stabilizer : ∀ σ : Ω ≃ₐ[k] Ω, (∀ j, σ (z j) = z j) → ∀ i, σ (y i) = y i) :
    IntermediateField.adjoin k (Set.range y) ≤ IntermediateField.adjoin k (Set.range z) := by
  let E := IntermediateField.adjoin k (Set.range z)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  apply fixed E (y i)
  intro σ
  refine stabilizer (σ.restrictScalars k) ?_ i
  intro j
  let a : E := ⟨z j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  exact σ.commutes a

theorem chart_fixed_coordinates
    (fixed : ∀ E : IntermediateField k Ω, ∀ x : Ω,
      (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)
    (y : I → Ω) (z : J → Ω)
    (stabilizer : ∀ σ : Ω ≃ₐ[k] Ω, (∀ i, σ (y i) = y i) ↔ ∀ j, σ (z j) = z j) :
    IntermediateField.adjoin k (Set.range y) = IntermediateField.adjoin k (Set.range z) :=
  le_antisymm (chart_coordinates_le_of_fixing fixed y z (fun σ => (stabilizer σ).mpr))
    (chart_coordinates_le_of_fixing fixed z y (fun σ => (stabilizer σ).mp))

theorem model_coordinate_field_of_stabilizer [CharZero k]
    {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (fixed : ∀ E : IntermediateField k Ω, ∀ x : Ω,
      (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)
    (y : I → Ω) (z : Fin n → Ω)
    (stabilizer : ∀ σ : Ω ≃ₐ[k] Ω, (∀ i, σ (y i) = y i) ↔ ∀ j, σ (z j) = z j)
    (models : ¬ Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range z)) →
      canonicalModel k (IntermediateField.adjoin k (Set.range z)))
    (f : K →ₐ[k] Ω) (W : IntermediateField k K)
    (eq : W.map f = IntermediateField.adjoin k (Set.range y)) :
    GeneralType k W :=
  model_coordinate_field z models f W (eq.trans (chart_fixed_coordinates fixed y z stabilizer))

end Q473Plus.Effect.Atlas

