import FamilyUnit

namespace Cartier473

theorem frame26 {R : Type*} [CommRing R] (J : Ideal R) (a b h : R)
    (N : ℕ) (w : Rˣ) (gen : J = Ideal.span {a})
    (reg : Function.Injective (fun t : R => a * t))
    (power : J ^ (2 * N) = Ideal.span {h}) (changeGen : b = a * (w : R)) :
    ∃ u v : Rˣ, h = a ^ (2 * N) * (u : R) ∧
      h = b ^ (2 * N) * (v : R) ∧ v = (w ^ (2 * N))⁻¹ * u := by
  obtain ⟨u, hu, _⟩ := familyUnit J a h N gen reg power
  refine ⟨u, (w ^ (2 * N))⁻¹ * u, hu, ?_, rfl⟩
  rw [changeGen, mul_pow, hu, mul_assoc]
  have cancel : w ^ (2 * N) * ((w ^ (2 * N))⁻¹ * u) = u := mul_inv_cancel_left _ _
  have coePow : ∀ n : ℕ, ((w ^ n : Rˣ) : R) = (w : R) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Units.val_mul, ih, pow_succ]
  simpa only [Units.val_mul, coePow] using congrArg (fun v : Rˣ => a ^ (2 * N) * (v : R)) cancel.symm

end Cartier473

