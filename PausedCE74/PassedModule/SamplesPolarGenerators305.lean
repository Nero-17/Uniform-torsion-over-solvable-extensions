import Mathlib

namespace Q473Plus.Effect.Payload

theorem polarGenerators305 {M : Type} [Field M] {a : ℕ}
    (S : Set (MvPolynomial (Fin a) M)) (y : Fin a → M)
    (h : ∀ p ∈ S, MvPolynomial.aeval y p = 0) :
    ∀ p ∈ Ideal.span S, MvPolynomial.aeval y p = 0 := by
  have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    exact h p hp
  intro p hp
  exact hle hp

#print axioms polarGenerators305
end Q473Plus.Effect.Payload
