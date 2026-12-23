import s05_kernel_field_degree
import s05_geo_conditional

namespace Q473

open Module

theorem geo_absolute_field {K L H J : Type*}
    [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [Group H] [Group J]
    (ρ : (L ≃ₐ[K] L) →* H) (r g : ℕ) (hr : r ≤ 4 * g ^ 2)
    (red : ρ.range →* J) (entries : J → Fin r → Fin r → Fin 3)
    (faithful : Function.Injective entries)
    (torsionFree : ∀ x : ρ.range, red x = 1 → ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) :
    let F := IntermediateField.fixedField ρ.ker
    finrank ℚ F ≤ finrank ℚ K * 3 ^ (16 * g ^ 4) ∧
      ∀ σ : L ≃ₐ[K] L, (∀ x ∈ F, σ x = x) ↔ ρ σ = 1 := by
  classical
  intro F
  letI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : Fintype ρ.range := Fintype.ofFinite _
  have rel : finrank K F = Fintype.card ρ.range :=
    (kernel_field_degree ρ).trans Nat.card_eq_fintype_card
  have tower : finrank ℚ F = finrank ℚ K * finrank K F :=
    (Module.finrank_mul_finrank ℚ K F).symm
  constructor
  · have h := (s05_geo_conditional r g (finrank ℚ K) (finrank K F) (finrank ℚ F)
      hr red entries faithful torsionFree rel.le tower).2.2
    rw [show (4 * g ^ 2) ^ 2 = 16 * g ^ 4 by ring] at h
    exact h
  · intro σ
    have eq : F.fixingSubgroup = ρ.ker := IntermediateField.fixingSubgroup_fixedField _
    rw [← IntermediateField.mem_fixingSubgroup_iff, eq, MonoidHom.mem_ker]

end Q473
