import Q473HilbertRatioAwayUniversal
namespace Q473Plus.Effect.Payload

theorem hilbertScalePivot473 {L : Type} [Field L] {n : ℕ}
    (x v : Fin n → L) (a : L) (ha : a ≠ 0) (h : x = a • v)
    (j : Fin n) (hj : x j ≠ 0) :
    v j ≠ 0 ∧ ∀ i : {i : Fin n // i ≠ j}, x i.val / x j = v i.val / v j := by
  subst x
  change a * v j ≠ 0 at hj
  refine ⟨right_ne_zero_of_mul hj, ?_⟩
  intro i
  change a * v i.val / (a * v j) = _
  exact mul_div_mul_left _ _ ha

#print axioms hilbertScalePivot473
end Q473Plus.Effect.Payload
