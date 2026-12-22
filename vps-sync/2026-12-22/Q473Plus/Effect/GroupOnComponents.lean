import Q473Plus.Effect.TranslationGroup
namespace Q473Plus.Effect.RankTables.StandardChart
theorem group_on_components {A X : Type} [AddCommGroup A] [TopologicalSpace X]
    (point : A → X) (onto : Function.Surjective fun a => ConnectedComponents.mk (point a))
    (translations : ∀ a, ∃ t : X ≃ₜ X, ∀ b, t (point b) = point (a+b)) :
    ∃ (_ : AddCommGroup (ConnectedComponents X)) (p : A →+ ConnectedComponents X),
      Function.Surjective p ∧ ∀ a, p a = ConnectedComponents.mk (point a) := by
  have move : ∀ a b c, ConnectedComponents.mk (point a) = ConnectedComponents.mk (point b) →
      ConnectedComponents.mk (point (c+a)) = ConnectedComponents.mk (point (c+b)) := by
    intro a b c h
    obtain ⟨t,ht⟩ := translations c
    rw [← ht, ← ht, ConnectedComponents.coe_eq_coe]
    have hmem : point b ∈ connectedComponent (point a) := by
      rw [ConnectedComponents.coe_eq_coe.mp h]
      exact mem_connectedComponent
    have hsub : t '' connectedComponent (point a) ⊆ connectedComponent (t (point a)) :=
      (isPreconnected_connectedComponent.image t t.continuous.continuousOn).subset_connectedComponent
        (Set.mem_image_of_mem t mem_connectedComponent)
    exact connectedComponent_eq (hsub (Set.mem_image_of_mem t hmem))
  obtain ⟨grp,p,hp⟩ := group_of_translation _ onto move
  refine ⟨grp,p,?_,hp⟩
  intro x
  obtain ⟨a,ha⟩ := onto x
  exact ⟨a,(hp a).trans ha⟩
end Q473Plus.Effect.RankTables.StandardChart
