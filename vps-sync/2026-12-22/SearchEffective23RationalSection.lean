import SearchEffective23ProductUse
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Payload Atlas

variable {J : Type} [Fintype J] {l n r : ℕ}
  (test : Formula ℚ (Fin n) → Bool) (e b c : ℕ)
  (X : Fin l → FractionPair ℚ n) (z : FractionPair ℚ n) (Y : J → FractionPair ℚ n)
  (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → ℚ)
  (v : Fin n → ℚ) (H : Fin l → ℚ) (s : ℚ) (T : J → ℚ)

set_option maxHeartbeats 2000000 in
theorem sectionSumRational23
    (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (hx : ∀ i, representsFraction v (X i) (H i)) (hs : representsFraction v z s)
    (hy : ∀ j, representsFraction v (Y j) (T j))
    (num : Fin r ≃ (Fin e → Fin (b+c) → Fin l))
    (u : Fin l × (J × Fin l) → ℕ → Code) (f : ℕ → ℕ → ℕ → Code)
    (rhs : Fin l × (J × Fin l) → Code)
    (hu : ∀ t (i : Fin r), value (u t i.val) = U t (num i))
    (hf : ∀ (i : Fin r) (k : Fin e) (j : Fin (b+c)),
      value (f i.val k.val j.val) = H (num i k j))
    (hr : ∀ i j q, value (rhs (i,j,q)) = s * (H i * (T j * H q ^ c)^e)) :
    sectionSumCheck test e b c X z Y U =
      decide (∀ i j q, isZero (sub (sectionLhs23 (u (i,j,q)) f r e (b+c))
        (rhs (i,j,q))) = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [sectionSumCheck_iff test e b c X z Y U v hz H s T hx hs hy, decide_eq_true_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro q
  rw [isZero_correct, value_sub, sub_eq_zero, hr i j q,
    sectionLhs23_value num (u (i,j,q)) f (U (i,j,q)) H (hu (i,j,q)) hf]
  simp only [smul_eq_mul]

#print axioms sectionSumRational23
end Q473Plus.Effect.FiniteProof.RationalCode
