import Q473Plus.Effect.SchemeComponentPoints
open AlgebraicGeometry
open scoped CategoryTheory
namespace Q473Plus.Effect.RankTables.StandardChart
theorem finite_type_components {Ω : Type} [Field Ω] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of Ω)) [LocallyOfFiniteType f] [CompactSpace X]
    {A : Type} (point : A → X) (cover : ∀ x : X, IsClosed {x} → ∃ a, point a = x) :
    LocallyConnectedSpace X ∧ Finite (ConnectedComponents X) ∧ DenseRange point := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : IsNoetherian X := {}
  obtain ⟨loc,fin,dense,_⟩ := scheme_component_points f point cover
  exact ⟨loc,fin,dense⟩
end Q473Plus.Effect.RankTables.StandardChart
