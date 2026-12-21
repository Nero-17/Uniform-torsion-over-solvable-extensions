import SamplesPolarLinearRead323

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarRowVector325 {M J : Type} [Field M] [Finite J]
    (S : Set (MvPolynomial J M)) {n : ℕ} (v : Fin n → MvPolynomial J M)
    (u : Fin n → M) (c : Fin n → J → Fin n → M)
    (unit : 1 - ∑ i, u i • v i ∈ Ideal.span S)
    (rows : ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ Ideal.span S)
    (y : J → M) (hy : ∀ p ∈ S, aeval y p = 0) :
    (fun i => aeval y (v i)) ≠ (0 : Fin n → M) ∧
    ∀ (z : J → M), (∀ p ∈ S, aeval z p = 0) →
      ∀ t : M, (∀ i, aeval y (v i) = t * aeval z (v i)) → t = 1 ∧ y = z := by
  have uy := (polarReductionEval322 S v u c unit rows y hy).1
  constructor
  · intro h
    have hz (i : Fin n) : aeval y (v i) = 0 := congrFun h i
    exact one_ne_zero (α := M) (by simpa only [hz, mul_zero, Finset.sum_const_zero] using uy)
  · intro z hz t ht
    have uz := (polarReductionEval322 S v u c unit rows z hz).1
    have hscale : t = 1 := by
      calc
        t = t * (∑ i, u i * aeval z (v i)) := by rw [← uz, mul_one]
        _ = ∑ i, u i * aeval y (v i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [ht i, mul_left_comm]
        _ = 1 := uy.symm
    refine ⟨hscale, ?_⟩
    have he (i : Fin n) : aeval y (v i) = aeval z (v i) := by
      rw [ht i, hscale, one_mul]
    funext j
    rw [polarLinearRead323 S v u c unit rows y hy j,
      polarLinearRead323 S v u c unit rows z hz j]
    simp only [he]

#print axioms polarRowVector325
end Q473Plus.Effect.Payload
