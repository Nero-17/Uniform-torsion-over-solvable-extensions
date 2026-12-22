import Q473Plus.Effect.GroupOnComponents
namespace Q473Plus.Effect.RankTables.StandardChart
theorem component_surjective {X A : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    (point : A → X) (dense : DenseRange point) :
    Function.Surjective fun a => ConnectedComponents.mk (point a) := by
  intro y
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe y
  have h := mem_closure_iff.mp (dense x) (connectedComponent x) isOpen_connectedComponent mem_connectedComponent
  obtain ⟨z,hz,a,rfl⟩ := h
  exact ⟨a,ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hz).symm⟩
end Q473Plus.Effect.RankTables.StandardChart
