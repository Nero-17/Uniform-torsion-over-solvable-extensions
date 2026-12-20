import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic
import CGeo

namespace Q473Plus.Effect.RankTables

theorem audit07_fixed_field_bound
    (g r : ℕ) (hr : r ≤ 4 * g ^ 2)
    {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L] (ρ : (L ≃ₐ[F] L) →* (Matrix (Fin r) (Fin r) (ZMod 3))ˣ) :
    Module.finrank F (IntermediateField.fixedField ρ.ker) ≤ 3 ^ (16 * g ^ 4) := by
  have h : Module.finrank F (IntermediateField.fixedField ρ.ker) =
      Nat.card ((L ≃ₐ[F] L) ⧸ ρ.ker) := by
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < Module.finrank (IntermediateField.fixedField ρ.ker) L from
        Module.finrank_pos)
    rw [Module.finrank_mul_finrank, IntermediateField.finrank_fixedField_eq_card,
      ← IsGalois.card_aut_eq_finrank F L]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker
  rw [h]
  classical
  let code : ZMod 3 ≃ Fin 3 := Fintype.equivFinOfCardEq (ZMod.card 3)
  let e := QuotientGroup.quotientKerEquivRange ρ
  let red : ((L ≃ₐ[F] L) ⧸ ρ.ker) ↪ (Fin r → Fin r → Fin 3) :=
    { toFun := fun x i j => code ((e x).val.val i j)
      inj' := by
        intro x y h
        apply e.injective
        apply Subtype.ext
        apply Units.ext
        apply Matrix.ext
        intro i j
        exact code.injective (congrFun (congrFun h i) j) }
  letI := Fintype.ofInjective red red.injective
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (Fin r → Fin r → Fin 3) :=
      Fintype.card_le_of_injective red red.injective
    _ = 3 ^ (r * r) := by simp [Fintype.card_fun, pow_mul]
    _ ≤ 3 ^ (16 * g ^ 4) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 3)
      exact (Nat.mul_le_mul hr hr).trans_eq (by ring)

#print axioms audit07_fixed_field_bound
end Q473Plus.Effect.RankTables
