import s05_order_basis_pass

namespace Q473.OrderBasis1506
open Q473.CE74
open scoped TensorProduct
noncomputable section

variable {E : Type*} [Ring E] {n : ℕ} (b : Module.Basis (Fin n) ℤ E)

def tensorBasis : Module.Basis (Fin n) ℚ (ℚ ⊗[ℤ] E) :=
  b.baseChange ℚ

def tensorInclusion (E : Type*) [Ring E] : E →+* (ℚ ⊗[ℤ] E) :=
  (Algebra.TensorProduct.includeRight : E →ₐ[ℤ] (ℚ ⊗[ℤ] E)).toRingHom

theorem tensorInclusion_apply (x : E) :
    tensorInclusion E x = (1 : ℚ) ⊗ₜ[ℤ] x := rfl

theorem tensorBasis_apply (i : Fin n) :
    tensorBasis b i = tensorInclusion E (b i) := by
  rw [tensorBasis, Module.Basis.baseChange_apply, tensorInclusion_apply]

theorem tensor_passes_iff :
    letI : FiniteDimensional ℚ (ℚ ⊗[ℤ] E) := Module.Finite.of_basis (tensorBasis b)
    List1506.passes (table b) (gram (table b)) ↔ (regular (tensorBasis b)).det ≠ 0 := by
  letI : FiniteDimensional ℚ (ℚ ⊗[ℤ] E) := Module.Finite.of_basis (tensorBasis b)
  exact passes_iff b (tensorBasis b) (tensorInclusion E) (tensorBasis_apply b)

end
end Q473.OrderBasis1506
