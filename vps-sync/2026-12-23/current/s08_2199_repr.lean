import Mathlib

variable {p : ℕ} [Fact p.Prime]

theorem bounded_repr_2199 (r : ℤ_[p]) :
    ∃ n : ℕ, n < p ∧ ∃ t : ℤ_[p], r = (n : ℤ_[p]) + (p : ℤ_[p]) * t := by
  let a : ZMod p := PadicInt.toZMod r
  refine ⟨a.val, a.val_lt, ?_⟩
  have d : (p : ℤ_[p]) ∣ r - (a.val : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val]
    exact sub_self a
  obtain ⟨t, ht⟩ := d
  exact ⟨t, (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)⟩

/-- The representative argument of commutator_cover_2199. -/
theorem repr_2199 (r : ℤ_[p]) :
    ∃ n : ℕ, ∃ t : ℤ_[p], r = (n : ℤ_[p]) + (p : ℤ_[p]) * t := by
  obtain ⟨n, _, h⟩ := bounded_repr_2199 r
  exact ⟨n, h⟩

#print axioms bounded_repr_2199
#print axioms repr_2199
