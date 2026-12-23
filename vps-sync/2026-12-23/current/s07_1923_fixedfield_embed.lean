import Mathlib

namespace Q473.FixedField1923

theorem fixedfield_embed {K Ω G : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Group G] [Finite G] (D : IntermediateField K Ω)
    [FiniteDimensional K D] [IsGalois K D]
    (q : (D ≃ₐ[K] D) →* G) (hq : Function.Surjective q) (H : Subgroup G) :
    let F := IntermediateField.fixedField (H.comap q)
    ∃ K' : IntermediateField K Ω, K' = F.map D.val ∧
      Module.finrank K K' = H.index ∧
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ x ∈ K', σ x = x) ↔
        (∀ y ∈ F, σ (D.val y) = D.val y) := by
  intro F
  refine ⟨F.map D.val, rfl, ?_, ?_⟩
  · rw [← (F.equivMap D.val).toLinearEquiv.finrank_eq,
      IntermediateField.finrank_eq_fixingSubgroup_index]
    unfold F
    rw [IntermediateField.fixingSubgroup_fixedField, H.index_comap_of_surjective hq]
  · intro σ
    constructor
    · exact fun h y hy => h (D.val y) ⟨y, hy, rfl⟩
    · rintro h _ ⟨y, hy, rfl⟩
      exact h y hy

end Q473.FixedField1923
