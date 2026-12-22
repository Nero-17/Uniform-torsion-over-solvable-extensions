import Q473Plus.Effect.GroundDegree
import Q473.ModelBridge.EndField

namespace Q473Plus.Effect.RankTables

theorem action_fixed_field {K : Type} [Field K] [NumberField K] {G : Type} [Group G] [Finite G]
    (τ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* G)
    (ho : IsOpen (τ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ Module.finrank K F = Nat.card τ.range ∧ F.fixingSubgroup = τ.ker := by
  obtain ⟨F,fin,_,deg,_,fix,_⟩ :=
    Q473.ModelBridge.end_field_of_range_bound τ ho (le_refl (Nat.card τ.range))
  exact ⟨F,fin,deg,fix⟩

end Q473Plus.Effect.RankTables
