import Mathlib

namespace Q473.Division

open Matrix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The two independent columns can be chosen in 24 and 20 ways. -/
theorem card_GL₂_five :
    Nat.card (GeneralLinearGroup (Fin 2) (ZMod 5)) = 480 := by
  refine (Matrix.card_GL_field (𝔽 := ZMod 5) 2).trans ?_
  norm_num [Fin.prod_univ_two, ZMod.card]

theorem card_SL₂_five :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
  refine (Matrix.card_SL_field (𝔽 := ZMod 5) 2).trans ?_
  norm_num [Fin.prod_univ_two, ZMod.card]

theorem card_center_SL₂_five :
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 5))) = 2 := by
  rw [Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity'
    (R := ZMod 5) (0 : Fin 2)).toEquiv, Fintype.card_fin]
  have h : IsPrimitiveRoot (-1 : ZMod 5) 2 :=
    IsPrimitiveRoot.neg_one (R := ZMod 5) (p := 5) (by decide)
  exact h.card_rootsOfUnity

theorem card_PSL₂_five :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) = 60 := by
  unfold Matrix.ProjectiveSpecialLinearGroup
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, card_SL₂_five, card_center_SL₂_five]

theorem card_nonzero_two_five :
    Nat.card {v : Fin 2 → ZMod 5 // v ≠ 0} = 24 := by
  have hzero : Fintype.card {v : Fin 2 → ZMod 5 // v = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun v => Subtype.ext v.property⟩
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_subtype_compl (fun v : Fin 2 → ZMod 5 => v = 0)).trans ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hzero]
  norm_num

/-- A nonzero column over a field can be completed to a determinant-one matrix. -/
theorem exists_SL₂_first_column {K : Type*} [Field K] (v : Fin 2 → K) (hv : v ≠ 0) :
    ∃ A : SpecialLinearGroup (Fin 2) K, A.1.mulVec (Pi.single 0 1) = v := by
  have h : IsCoprime (v 0) (v 1) := by
    by_cases h₀ : v 0 = 0
    · have h₁ : v 1 ≠ 0 := by
        intro h₁
        apply hv
        funext i
        fin_cases i
        · exact h₀
        · exact h₁
      exact ⟨0, (v 1)⁻¹, by rw [zero_mul, zero_add, inv_mul_cancel₀ h₁]⟩
    · exact ⟨(v 0)⁻¹, 0, by rw [zero_mul, add_zero, inv_mul_cancel₀ h₀]⟩
  obtain ⟨A, h₀, h₁⟩ := h.exists_SL2_col 0
  refine ⟨A, ?_⟩
  rw [Matrix.mulVec_single_one]
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Transitivity holds already in the special linear group. -/
theorem SL₂_transitive_nonzero {K : Type*} [Field K] (v w : Fin 2 → K)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ A : SpecialLinearGroup (Fin 2) K, A.1.mulVec v = w := by
  obtain ⟨A, hA⟩ := exists_SL₂_first_column v hv
  obtain ⟨B, hB⟩ := exists_SL₂_first_column w hw
  refine ⟨B * A⁻¹, ?_⟩
  rw [← hA, Matrix.mulVec_mulVec]
  change (B * A⁻¹ * A).1.mulVec (Pi.single 0 1) = w
  rw [mul_assoc, inv_mul_cancel, mul_one]
  exact hB

theorem GL₂_five_transitive_nonzero (v w : Fin 2 → ZMod 5) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ A : GeneralLinearGroup (Fin 2) (ZMod 5), A.val.mulVec v = w := by
  obtain ⟨A, hA⟩ := SL₂_transitive_nonzero v w hv hw
  exact ⟨SpecialLinearGroup.toGL A, hA⟩

end Q473.Division
