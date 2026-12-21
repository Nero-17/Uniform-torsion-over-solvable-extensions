import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarQuotient304 {M : Type} [Field M] {a : ℕ}
    (I : Ideal (MvPolynomial (Fin a) M)) (y : Fin a → M)
    (vanish : ∀ p ∈ I, MvPolynomial.aeval y p = 0) :
    ∃ φ : (MvPolynomial (Fin a) M ⧸ I) →ₐ[M] M,
      ∀ i, φ (Ideal.Quotient.mk I (MvPolynomial.X i)) = y i := by
  refine ⟨Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) vanish, ?_⟩
  intro i
  change MvPolynomial.aeval y (MvPolynomial.X i : MvPolynomial (Fin a) M) = y i
  rw [MvPolynomial.aeval_X]

theorem polarQuotient304_eval {M : Type} [Field M] {a : ℕ}
    (I : Ideal (MvPolynomial (Fin a) M)) (y : Fin a → M)
    (vanish : ∀ p ∈ I, MvPolynomial.aeval y p = 0) :
    ∃ φ : (MvPolynomial (Fin a) M ⧸ I) →ₐ[M] M,
      ∀ p, φ (Ideal.Quotient.mk I p) = MvPolynomial.aeval y p := by
  exact ⟨Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) vanish, fun _ => rfl⟩

#print axioms polarQuotient304
#print axioms polarQuotient304_eval
end Q473Plus.Effect.Payload
