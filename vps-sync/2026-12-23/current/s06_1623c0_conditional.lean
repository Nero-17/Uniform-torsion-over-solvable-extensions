import Mathlib

namespace Q473.Period1623

/-- The endpoint map on based loops descends through the cycle class map.
The covering and full-lattice data are supplied by the uniformization. -/
theorem homology_periods
    {P H L R : Type*} [AddCommGroup H] [AddCommGroup L] [Ring R] [Module R L]
    (cycle : P → H) (endpoint : P → L)
    (cycles : Function.Surjective cycle) (periods : Function.Surjective endpoint)
    (homotopy : ∀ p q, endpoint p = endpoint q → cycle p = cycle q)
    (integral : H →ₗ[ℤ] L) (lift : ∀ p, integral (cycle p) = endpoint p)
    (g : ℕ) (full : Module.finrank ℤ L = 2 * g) :
    Module.finrank ℤ H = 2 * g ∧
    ∃ (e : H ≃ₗ[ℤ] L) (act : R → H → H),
      (∀ p, e (cycle p) = endpoint p) ∧
      (∀ r x, e (act r x) = r • e x) ∧
      (∀ x, act 1 x = x) ∧
      (∀ r s x, act (r * s) x = act r (act s x)) ∧
      (∀ r s x, act (r + s) x = act r x + act s x) ∧
      (∀ r x y, act r (x + y) = act r x + act r y) := by
  have bij : Function.Bijective integral := by
    constructor
    · intro x y h
      obtain ⟨p, rfl⟩ := cycles x
      obtain ⟨q, rfl⟩ := cycles y
      rw [lift, lift] at h
      exact homotopy p q h
    · intro z
      obtain ⟨p, rfl⟩ := periods z
      exact ⟨cycle p, lift p⟩
  let e := LinearEquiv.ofBijective integral bij
  refine ⟨e.finrank_eq.trans full, e, fun r x => e.symm (r • e x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lift
  · intro r x
    exact e.apply_symm_apply _
  · intro x
    simp
  · intro r s x
    simp only [mul_smul, LinearEquiv.apply_symm_apply]
  · intro r s x
    simp only [add_smul, map_add]
  · intro r x y
    simp only [map_add, smul_add]

end Q473.Period1623
