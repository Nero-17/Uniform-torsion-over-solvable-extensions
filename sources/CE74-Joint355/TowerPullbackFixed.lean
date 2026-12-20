import TowerModels

namespace Q473Plus.Cad

/-- The two actions on the fixed level fix the same pullback. -/
theorem pullback_coordinate_inputs {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (pull : ∀ n, K n →ₐ[ℂ] Ω)
    (onH : ∀ n, ∀ g ∈ H, ∀ z, σ g (pull n z) = pull n z)
    (onN : ∀ n, ∀ g ∈ N n, ∀ z, σ g (pull n z) = pull n z)
    {I : ℕ → Type} (y : ∀ n, I n → K n)
    (nonconstant : ∀ n, ∃ i, y n i ∉ (⊥ : IntermediateField ℂ (K n))) :
    (∀ n, ∃ i, pull n (y n i) ∉ (⊥ : IntermediateField ℂ Ω)) ∧
    (∀ n, ∀ g ∈ H ⊔ N n, ∀ i, σ g (pull n (y n i)) = pull n (y n i)) := by
  constructor
  · intro n
    obtain ⟨i, hi⟩ := nonconstant n
    refine ⟨i, fun h => hi ?_⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h
    apply IntermediateField.mem_bot.mpr
    exact ⟨c, (pull n).injective ((pull n).commutes c |>.trans hc)⟩
  · intro n
    let S : Subgroup G := {
      carrier := {g | ∀ z, σ g (pull n z) = pull n z}
      one_mem' := by intro z; simp
      mul_mem' := by
        intro a b ha hb z
        rw [map_mul, AlgEquiv.mul_apply, hb z, ha z]
      inv_mem' := by
        intro a ha z
        apply (σ a).injective
        change (σ a * σ a⁻¹) (pull n z) = σ a (pull n z)
        rw [← map_mul, mul_inv_cancel, map_one, ha z]
        rfl }
    have hle : H ⊔ N n ≤ S := sup_le (fun g hg => onH n g hg) (fun g hg => onN n g hg)
    intro g hg i
    exact hle hg (y n i)

end Q473Plus.Cad
