import Mathlib

namespace Q473.CE74.GramShear

/-- The four equations clear the denominators in the four blocks of
the scaled Gram matrix. The ring may itself be a matrix order. -/
theorem integral_blocks {R : Type*} [Ring R] [StarRing R]
    (Z : R) (hz : star Z = -Z) (a c p : ℤ)
    (ha : p^2 ∣ 1 + a^2) (hc : p^2 ∣ 1 + 2*a*c) :
    let A := 1 + a^2
    let B := a + c*(1 + a^2)
    let D := 1 + 2*a*c + (1 + a^2)*c^2
    ∃ U V W X : R,
      A • (1 : R) + B • Z + B • star Z + D • (star Z * Z) = (p^2) • U ∧
      B • (1 : R) + D • star Z = V ∧
      B • (1 : R) + D • Z = W ∧
      (p^2) • (D • (1 : R)) = X := by
  dsimp only
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hc
  have hd : 1 + 2*a*c + (1 + a^2)*c^2 = p^2 * (v + u*c^2) := by
    rw [hu, hv]
    ring
  refine ⟨u • (1 : R) + (v + u*c^2) • (star Z * Z), _, _, _, ?_, rfl, rfl, rfl⟩
  rw [hd, hu, hz, smul_neg, add_neg_cancel_right, mul_smul, mul_smul, smul_add]

end Q473.CE74.GramShear
