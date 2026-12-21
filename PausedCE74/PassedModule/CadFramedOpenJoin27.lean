import CadSameImagePoint25
namespace Q473Plus.Cad
theorem selected_cover27 {G Γ P D : Type} [Group G] [Group Γ] [Group P] [Group D]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : P →* G) (ρ : D →* G) (same : χ.range = ρ.range)
    (π : G →* Γ) (surj : Function.Surjective (π.comp ρ))
    (N : Subgroup G) (op : IsOpen (N : Set G))
    (Q : Subgroup G → Prop)
    (cover : ∀ T : Subgroup G, IsOpen (T : Set G) →
      (∀ g : G, ∃ y ∈ T, y⁻¹ * g ∈ π.ker) → Q T) :
    χ.range ≤ ρ.range ⊔ N ∧ Q (ρ.range ⊔ N) := by
  refine ⟨same.le.trans le_sup_left, cover _ ?_ ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro g hg
    have ho : IsOpen ((fun z : G => g⁻¹ * z) ⁻¹' (N : Set G)) :=
      op.preimage (continuous_const.mul continuous_id)
    apply Filter.mem_of_superset (ho.mem_nhds (show g⁻¹ * g ∈ N by simp))
    intro z hz
    have h : g⁻¹ * z ∈ ρ.range ⊔ N := (show N ≤ ρ.range ⊔ N from le_sup_right) hz
    simpa using (ρ.range ⊔ N).mul_mem hg h
  · intro g
    obtain ⟨ω,hω⟩ := surj (π g)
    change π (ρ ω) = π g at hω
    refine ⟨ρ ω,(show ρ.range ≤ ρ.range ⊔ N from le_sup_left) ⟨ω,rfl⟩,?_⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,hω,inv_mul_cancel]
end Q473Plus.Cad
