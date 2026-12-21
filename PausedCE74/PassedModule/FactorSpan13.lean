import FieldTensor12
import FactorRange12

open scoped TensorProduct
namespace Q473Plus.Lie.Primes

theorem factorRange_integralSpan13 {R A M : Type} [Ring R] [Ring A] [Algebra ℂ A]
    [Ring M] [Algebra ℂ M] (α : (ℂ ⊗[ℤ] R) →ₐ[ℂ] A)
    (surj : Function.Surjective α) (ψ : A →ₐ[ℂ] M) (u : R → M)
    (compat : ∀ r, ψ (α ((1 : ℂ) ⊗ₜ[ℤ] r)) = u r) :
    ψ.range.toSubmodule = Submodule.span ℂ (Set.range u) := by
  apply le_antisymm
  · intro x hx
    change ∃ a, ψ a = x at hx
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := surj a
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    | tmul c r =>
      have eq : c ⊗ₜ[ℤ] r = c • ((1 : ℂ) ⊗ₜ[ℤ] r) := by
        change c ⊗ₜ[ℤ] r = (c * 1) ⊗ₜ[ℤ] r
        rw [mul_one]
      rw [eq, map_smul, map_smul, compat]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact ⟨α ((1 : ℂ) ⊗ₜ[ℤ] r), compat r⟩

end Q473Plus.Lie.Primes

