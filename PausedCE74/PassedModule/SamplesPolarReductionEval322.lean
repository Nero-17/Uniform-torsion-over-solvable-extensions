import Mathlib

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarReductionEval322 {M J : Type} [Field M] [Finite J]
    (S : Set (MvPolynomial J M)) {n : ℕ} (v : Fin n → MvPolynomial J M)
    (u : Fin n → M) (c : Fin n → J → Fin n → M)
    (unit : 1 - ∑ i, u i • v i ∈ Ideal.span S)
    (rows : ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ Ideal.span S)
    (y : J → M) (hy : ∀ p ∈ S, aeval y p = 0) :
    (1 = ∑ i, u i * aeval y (v i)) ∧
    ∀ i j, aeval y (v i) * y j = ∑ k, c i j k * aeval y (v k) := by
  have hle : Ideal.span S ≤ RingHom.ker (aeval y).toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    exact hy p hp
  have hz (p : MvPolynomial J M) (hp : p ∈ Ideal.span S) : aeval y p = 0 :=
    hle hp
  constructor
  · simpa only [map_sub, map_one, map_sum, map_smul, smul_eq_mul, sub_eq_zero]
      using hz _ unit
  · intro i j
    simpa only [map_sub, map_mul, aeval_X, map_sum, map_smul, smul_eq_mul, sub_eq_zero]
      using hz _ (rows i j)

#print axioms polarReductionEval322
end Q473Plus.Effect.Payload
