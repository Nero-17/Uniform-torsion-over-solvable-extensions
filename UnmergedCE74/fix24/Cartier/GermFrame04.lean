import RankUnit

namespace Cartier473

variable {R : Type*} [CommRing R]

/-- Use the very frame returned by rankUnit, with its given equation h.
The hyperplane generator has coordinate u in the induced power frame. -/
theorem germFrame04 (J : Ideal R) (e : R ≃ₗ[R] J) (N : ℕ) (h : R)
    (compare : ∃! u : Rˣ, h = (e 1 : R) ^ (2 * N) * (u : R)) :
    ∃ E : R ≃ₗ[R] ↥(J ^ (2 * N)),
      (∀ t : R, (E t : R) = (e 1 : R) ^ (2 * N) * t) ∧
      ∃! u : Rˣ, h = (E (u : R) : R) := by
  have eval (t : R) : (e t : R) = (e 1 : R) * t := by
    have eq := congrArg (fun z : J => (z : R)) (e.map_smul t (1 : R))
    change (e (t * 1) : R) = t * (e 1 : R) at eq
    rw [mul_one, mul_comm t] at eq
    exact eq
  have gen : J = Ideal.span {(e 1 : R)} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨t, ht⟩ := e.surjective ⟨x, hx⟩
      apply Ideal.mem_span_singleton.mpr
      exact ⟨t, (congrArg (fun z : J => (z : R)) ht).symm.trans (eval t)⟩
    · apply Ideal.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact (e 1).property
  have reg : Function.Injective (fun t : R => (e 1 : R) * t) := by
    intro x y eq
    apply e.injective
    exact Subtype.ext ((eval x).trans (eq.trans (eval y).symm))
  have regPow (n : ℕ) : Function.Injective (fun t : R => (e 1 : R) ^ n * t) := by
    induction n with
    | zero =>
      intro x y eq
      simpa only [pow_zero, one_mul] using eq
    | succ n ih =>
      intro x y eq
      apply ih
      apply reg
      simpa only [pow_succ', mul_assoc] using eq
  have power : J ^ (2 * N) = Ideal.span {(e 1 : R) ^ (2 * N)} := by
    exact (congrArg (fun K : Ideal R => K ^ (2 * N)) gen).trans
      (by rw [Ideal.span_singleton_pow])
  obtain ⟨E, he⟩ := regularIdealFrame _ _ power (regPow (2 * N))
  refine ⟨E, he, ?_⟩
  simpa only [he] using compare

end Cartier473
