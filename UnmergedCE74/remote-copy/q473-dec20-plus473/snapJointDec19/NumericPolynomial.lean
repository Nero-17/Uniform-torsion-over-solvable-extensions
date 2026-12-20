import Mathlib.Algebra.Polynomial.Roots

namespace Q473Plus.Effect.Payload
open Polynomial

theorem numericPolynomial {ι L : Type*} [Field L] {pts : Set (ι → L)}
    (h : pts.Finite) :
    ∃ p : ι → Polynomial L, (∀ i, p i ≠ 0) ∧
      ∀ x ∈ pts, ∀ i, (p i).eval (x i) = 0 := by
  classical
  refine ⟨fun i => ∏ x ∈ h.toFinset, (X - C (x i)), ?_, ?_⟩
  · intro i
    exact Finset.prod_ne_zero_iff.mpr fun x _ => X_sub_C_ne_zero (x i)
  · intro x hx i
    change evalRingHom (x i) (∏ y ∈ h.toFinset, (X - C (y i))) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (h.mem_toFinset.mpr hx) (by simp)

end Q473Plus.Effect.Payload
