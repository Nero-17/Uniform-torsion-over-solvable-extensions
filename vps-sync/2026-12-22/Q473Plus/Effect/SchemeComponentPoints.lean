import Q473Plus.Effect.NoetherianLocal
import Q473Plus.Effect.DenseComponents
open AlgebraicGeometry
open scoped CategoryTheory
namespace Q473Plus.Effect.RankTables.StandardChart
theorem scheme_component_points {Ω : Type} [Field Ω] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of Ω)) [LocallyOfFiniteType f] [IsNoetherian X]
    {A : Type} (point : A → X) (cover : ∀ x : X, IsClosed {x} → ∃ a, point a = x) :
    LocallyConnectedSpace X ∧ Finite (ConnectedComponents X) ∧ DenseRange point ∧
      Function.Surjective fun a => ConnectedComponents.mk (point a) := by
  letI : LocallyConnectedSpace X := noetherian_local X
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have h : closedPoints X ⊆ Set.range point := fun x hx => cover x hx
  have d : DenseRange point := by
    intro x
    apply closure_mono h
    rw [closure_closedPoints]
    exact Set.mem_univ _
  exact ⟨inferInstance,inferInstance,d,component_surjective point d⟩
end Q473Plus.Effect.RankTables.StandardChart
