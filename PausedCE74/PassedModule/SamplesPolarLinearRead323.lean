import SamplesPolarReductionEval322

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarLinearRead323 {M J : Type} [Field M] [Finite J]
    (S : Set (MvPolynomial J M)) {n : ℕ} (v : Fin n → MvPolynomial J M)
    (u : Fin n → M) (c : Fin n → J → Fin n → M)
    (unit : 1 - ∑ i, u i • v i ∈ Ideal.span S)
    (rows : ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ Ideal.span S)
    (y : J → M) (hy : ∀ p ∈ S, aeval y p = 0) :
    ∀ j, y j = ∑ i, u i * ∑ k, c i j k * aeval y (v k) := by
  obtain ⟨one, mul⟩ := polarReductionEval322 S v u c unit rows y hy
  intro j
  calc
    y j = (1 : M) * y j := (one_mul _).symm
    _ = (∑ i, u i * aeval y (v i)) * y j := congrArg (fun t => t * y j) one
    _ = ∑ i, u i * ∑ k, c i j k * aeval y (v k) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul i j]

#print axioms polarLinearRead323
end Q473Plus.Effect.Payload
