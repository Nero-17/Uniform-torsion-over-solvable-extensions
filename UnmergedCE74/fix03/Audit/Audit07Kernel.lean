import Audit07Next

namespace Q473Plus.Effect.RankTables

theorem audit07_kernel_eq {Γ G H : Type} [Group Γ] [Finite Γ] [Group G] [Group H]
    (σ : Γ →* G) (red : G →* H)
    (tf : ∀ x : G, x ∈ red.ker → IsOfFinOrder x → x = 1) :
    (red.comp σ).ker = σ.ker := by
  ext x
  change red (σ x) = 1 ↔ σ x = 1
  constructor
  · intro h
    apply tf (σ x) h
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf x, orderOf_pos x, by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩
  · intro h
    rw [h, map_one]

theorem audit07_integral_fixed_bound
    (g r : ℕ) (hr : r ≤ 4 * g ^ 2)
    {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (σ : (L ≃ₐ[F] L) →* (Matrix (Fin r) (Fin r) ℤ)ˣ)
    (red : (Matrix (Fin r) (Fin r) ℤ)ˣ →* (Matrix (Fin r) (Fin r) (ZMod 3))ˣ)
    (tf : ∀ x, x ∈ red.ker → IsOfFinOrder x → x = 1) :
    Module.finrank F (IntermediateField.fixedField σ.ker) ≤ 3 ^ (16 * g ^ 4) := by
  rw [← audit07_kernel_eq σ red tf]
  exact audit07_fixed_field_bound g r hr (red.comp σ)

#print axioms audit07_integral_fixed_bound
end Q473Plus.Effect.RankTables
