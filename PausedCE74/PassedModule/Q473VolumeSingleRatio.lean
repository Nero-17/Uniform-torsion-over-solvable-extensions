import Mathlib
namespace Q473Plus.Cad

/-- A common positive degree for each rational expression in section ratios.
The degree may depend on the expression. -/
theorem volume_single_ratio {F : Type*} [Field F] [Algebra ℂ F]
    (S : ℕ → Submodule ℂ F)
    (mul : ∀ m n, ∀ x ∈ S m, ∀ y ∈ S n, x * y ∈ S (m+n))
    (j : ℕ) (hj : 0 < j) (h : F) (hh : h ∈ S j) (hn : h ≠ 0)
    (generate : IntermediateField.adjoin ℂ (Set.range fun t : S j => t.val / h) = ⊤)
    (x : F) : ∃ n : ℕ, 0 < n ∧ ∃ a ∈ S n, ∃ b ∈ S n, b ≠ 0 ∧ x = a / b := by
  let T : IntermediateField ℂ F :=
    { carrier := {z | ∃ n : ℕ, 0 < n ∧ ∃ a ∈ S n, ∃ b ∈ S n, b ≠ 0 ∧ z = a / b}
      zero_mem' := ⟨j, hj, 0, (S j).zero_mem, h, hh, hn, (zero_div h).symm⟩
      one_mem' := ⟨j, hj, h, hh, h, hh, hn, (div_self hn).symm⟩
      add_mem' := by
        rintro _ _ ⟨m, hm, a, ha, b, hb, hbn, rfl⟩ ⟨n, hn', c, hc, d, hd, hdn, rfl⟩
        refine ⟨m+n, by omega, a*d + b*c, (S _).add_mem (mul m n a ha d hd)
          (mul m n b hb c hc), b*d, mul m n b hb d hd, mul_ne_zero hbn hdn, ?_⟩
        field_simp
        <;> ring
      mul_mem' := by
        rintro _ _ ⟨m, hm, a, ha, b, hb, hbn, rfl⟩ ⟨n, hn', c, hc, d, hd, hdn, rfl⟩
        exact ⟨m+n, by omega, a*c, mul m n a ha c hc, b*d, mul m n b hb d hd,
          mul_ne_zero hbn hdn, div_mul_div_comm a b c d⟩
      inv_mem' := by
        rintro _ ⟨n, hp, a, ha, b, hb, hbn, rfl⟩
        by_cases hzero : a = 0
        · exact ⟨n, hp, 0, (S n).zero_mem, b, hb, hbn, by simp [hzero]⟩
        · exact ⟨n, hp, b, hb, a, ha, hzero, inv_div _ _⟩
      algebraMap_mem' := by
        intro c
        exact ⟨j, hj, c • h, (S j).smul_mem c hh, h, hh, hn,
          by rw [Algebra.smul_def, mul_div_cancel_right₀ _ hn]⟩ }
  have incl : IntermediateField.adjoin ℂ (Set.range fun t : S j => t.val / h) ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨t, rfl⟩
    exact ⟨j, hj, t.val, t.property, h, hh, hn, rfl⟩
  rw [generate] at incl
  exact incl (show x ∈ (⊤ : IntermediateField ℂ F) from trivial)

#print axioms volume_single_ratio
end Q473Plus.Cad
