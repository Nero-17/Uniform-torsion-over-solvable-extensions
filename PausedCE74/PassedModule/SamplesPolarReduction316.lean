import SamplesPolarQuotientSpan310
import SamplesPolarSpanMul311
import SamplesPolarSpanRows312
import SamplesPolarSpanOne314
import SamplesPolarQuotient304
import SamplesPolarGenerators305

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarReduction316 {M : Type} [Field M] {a n : ℕ}
    (S : Set (MvPolynomial (Fin a) M)) (v : Fin n → MvPolynomial (Fin a) M)
    (u : Fin n → M) (c : Fin n → Fin a → Fin n → M)
    (unitRow : 1 - ∑ i, u i • v i ∈ Ideal.span S)
    (rows : ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ Ideal.span S) :
    FiniteDimensional M (MvPolynomial (Fin a) M ⧸ Ideal.span S) ∧
    ∀ y : Fin a → M, (∀ p ∈ S, aeval y p = 0) →
      ∃ φ : (MvPolynomial (Fin a) M ⧸ Ideal.span S) →ₐ[M] M,
        ∀ i, φ (Ideal.Quotient.mk (Ideal.span S) (X i)) = y i := by
  constructor
  · exact polarQuotientSpan310 (Ideal.span S)
      (fun i => Ideal.Quotient.mk (Ideal.span S) (v i))
      (polarSpanOne314 (Ideal.span S) v u unitRow)
      (polarSpanMul311 (Ideal.span S) _ (polarSpanRows312 (Ideal.span S) v c rows))
  · intro y hy
    exact polarQuotient304 (Ideal.span S) y (polarGenerators305 S y hy)

#print axioms polarReduction316
end Q473Plus.Effect.Payload
