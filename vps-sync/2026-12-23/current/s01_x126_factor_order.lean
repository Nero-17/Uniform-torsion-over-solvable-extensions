import Mathlib

namespace Q473Plus.Exact.FactorOrder126

variable {G : Type*} [AddCommGroup G] {g p : ℕ} {e : Fin (2 * g) → ℕ}

theorem exact_point (h : Nonempty (G ≃+ (∀ i, ZMod (p ^ e i))))
    (j : Fin (2 * g)) : ∃ x : G, addOrderOf x = p ^ e j := by
  obtain ⟨f⟩ := h
  let y : ∀ i, ZMod (p ^ e i) := fun i => if i = j then 1 else 0
  let x := f.symm y
  have hx : f x = y := f.apply_symm_apply y
  refine ⟨x, Nat.dvd_antisymm ?_ ?_⟩
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply f.injective
    rw [map_nsmul, hx, map_zero]
    funext i
    rw [Pi.smul_apply, Pi.zero_apply]
    by_cases hi : i = j
    · subst i
      rw [show y j = 1 by simp [y], nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    · simp [y, hi]
  · have hz := congrArg f (addOrderOf_nsmul_eq_zero x)
    rw [map_nsmul, hx, map_zero] at hz
    have hj := congrFun hz j
    rw [Pi.smul_apply, Pi.zero_apply, show y j = 1 by simp [y],
        nsmul_eq_mul, mul_one] at hj
    exact (ZMod.natCast_eq_zero_iff _ _).mp hj

theorem exponent_bound (h : Nonempty (G ≃+ (∀ i, ZMod (p ^ e i)))) (B : ℕ)
    (bound : ∀ k : ℕ, ∀ x : G, addOrderOf x = p ^ k → k ≤ B) :
    ∀ j, e j ≤ B := by
  intro j
  obtain ⟨x, hx⟩ := exact_point h j
  exact bound (e j) x hx

end Q473Plus.Exact.FactorOrder126
