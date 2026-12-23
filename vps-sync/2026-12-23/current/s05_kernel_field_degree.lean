import Mathlib

namespace Q473

theorem kernel_field_degree {K L H : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [Group H]
    (ρ : (L ≃ₐ[K] L) →* H) :
    Module.finrank K (IntermediateField.fixedField ρ.ker) = Nat.card ρ.range := by
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < Module.finrank (IntermediateField.fixedField ρ.ker) L from Module.finrank_pos)
  rw [Module.finrank_mul_finrank, IntermediateField.finrank_fixedField_eq_card,
    ← Subgroup.index_ker, Subgroup.index_mul_card, IsGalois.card_aut_eq_finrank]

end Q473
