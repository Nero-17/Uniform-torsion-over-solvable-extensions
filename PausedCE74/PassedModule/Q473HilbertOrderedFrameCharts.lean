import HilbertPolarGeometry

namespace Q473Plus.Effect.Payload

theorem hilbert_chart_scalar473 {L : Type} [Field L] {r : ℕ}
    (x y : Fin r → L) (j : Fin r) (hx : x j ≠ 0) (hy : y j ≠ 0) :
    (∀ i, x i / x j = y i / y j) ↔ ∃ c : L, c ≠ 0 ∧ x = c • y := by
  constructor
  · intro h
    refine ⟨x j / y j, div_ne_zero hx hy, ?_⟩
    funext i
    change x i = (x j / y j) * y i
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hy).2
    exact ((div_eq_div_iff hx hy).1 (h i)).trans (mul_comm _ _)
  · rintro ⟨c, hc, rfl⟩ i
    change (c * y i) / (c * y j) = y i / y j
    exact mul_div_mul_left _ _ hc

theorem hilbert_ordered_frame_charts473 {L : Type} [Field L] {r : ℕ} {M : Type}
    (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) (x y : M → Fin r → L)
    (j : M → Fin r) (hx : ∀ a, e (x a) (j a) ≠ 0) (hy : ∀ a, e (y a) (j a) ≠ 0) :
    (∀ a i, e (x a) i / e (x a) (j a) = e (y a) i / e (y a) (j a)) ↔
      ∀ a, ∃ c : L, c ≠ 0 ∧ x a = c • y a := by
  apply forall_congr'
  intro a
  rw [hilbert_chart_scalar473 _ _ _ (hx a) (hy a)]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, e.injective ?_⟩
    rw [map_smul, h]
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by rw [h, map_smul]⟩

theorem hilbert_chart_cocycle473 {L : Type} [Field L] {r : ℕ}
    (x : Fin r → L) (j k l : Fin r)
    (hj : x j ≠ 0) (hk : x k ≠ 0) (hl : x l ≠ 0) :
    ∀ i, ((x i / x j) / (x k / x j)) / ((x l / x j) / (x k / x j)) =
      (x i / x j) / (x l / x j) := by
  intro i
  field_simp

end Q473Plus.Effect.Payload
