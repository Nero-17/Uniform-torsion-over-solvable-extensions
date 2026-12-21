import TateGeo109

namespace Q473Plus

theorem cad112_finite_restrictions {C X α β : Type*} [Finite C]
    {G L Γ : Type*} [Group G] [Group L] [Group Γ] {d : ℕ}
    (component : X → C) (res : X → α)
    (images : C → Set α) (hi : ∀ c, (images c).Finite)
    (cad : ∀ x, res x ∈ images (component x))
    (e : X → G ≃* L) (ρ : X → Γ →* G) (σ : X → Γ →* L)
    (same : ∀ x t, e x (ρ x t) = σ x t)
    (bound : ∀ x, (ρ x).range.index ≤ d)
    (label : C → α → Subgroup L → β)
    (finite : ∀ c, ∀ a ∈ images c,
      (label c a '' {H : Subgroup L | H.index ≤ d}).Finite) :
    (Set.range (fun x => label (component x) (res x) (σ x).range)).Finite := by
  have hf : (⋃ c, ⋃ a ∈ images c,
      label c a '' {H : Subgroup L | H.index ≤ d}).Finite :=
    Set.finite_iUnion (fun c => (hi c).biUnion (finite c))
  apply hf.subset
  rintro _ ⟨x, rfl⟩
  refine Set.mem_iUnion.mpr ⟨component x, Set.mem_iUnion.mpr ⟨res x,
    Set.mem_iUnion.mpr ⟨cad x, (σ x).range, ?_, rfl⟩⟩⟩
  exact restrictionIndex109 (e x) (ρ x) (σ x) (same x) (bound x)

end Q473Plus
