import Mathlib

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarSpanMul311 {M : Type} [Field M] {a n : ℕ}
    (I : Ideal (MvPolynomial (Fin a) M))
    (v : Fin n → (MvPolynomial (Fin a) M ⧸ I))
    (rows : ∀ i j, v i * Ideal.Quotient.mk I (X j) ∈ Submodule.span M (Set.range v)) :
    ∀ x ∈ Submodule.span M (Set.range v), ∀ j,
      x * Ideal.Quotient.mk I (X j) ∈ Submodule.span M (Set.range v) := by
  intro x hx j
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact rows i j
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [add_mul]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hy

#print axioms polarSpanMul311
end Q473Plus.Effect.Payload
