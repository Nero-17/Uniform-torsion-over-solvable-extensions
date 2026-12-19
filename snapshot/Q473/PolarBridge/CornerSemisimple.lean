import Q473.PolarBridge.BettiComparison

namespace Q473.PolarBridge
open Matrix
open scoped Matrix.Norms.Frobenius

variable {R S A : Type} [Ring R] [Ring S] [StarRing S] [Ring A] [Algebra ℚ A]
  [FiniteDimensional ℚ A] {N : ℕ}

/-- A nilpotent compression of the adjoint times the original operator
forces the original operator to vanish. The corner idempotent need not
be self-adjoint. -/
theorem corner_zero (D : BettiComparison S N) (F : ZarhinFactor R S) (r : R)
    (nil : IsNilpotent (F.compress (star (F.extend r)) * r)) : r = 0 := by
  letI := D.ring
  letI := D.starA
  letI := D.alg
  have pospow (z : R) (l : ℕ) : F.extend (z^(l+1)) = (F.extend z)^(l+1) := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ _ (l+1), F.extend_mul, ih, ← pow_succ]
  have lift (z : R) (h : IsNilpotent z) : IsNilpotent (F.extend z) := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n+1, by rw [← pospow, pow_succ, hn, zero_mul, map_zero]⟩
  have zeroTrace := (Matrix.isNilpotent_trace_of_isNilpotent
    ((lift _ nil).map D.realAction)).eq_zero
  have trans (v : S) : D.realAction (star v) = (D.realAction v)ᵀ :=
    (congrArg D.ρ (D.hstar v)).trans (D.hρ _)
  rw [F.extend_mul, F.extend_compress, mul_assoc, ← F.extend_mul, one_mul,
    map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, ← F.extend_mul, mul_one,
    Matrix.trace_mul_comm, trans, betti_matrix_trace_norm] at zeroTrace
  have inj : Function.Injective D.realAction :=
    (bettiReal_injective D.rat D.ρ D.B D.C D.inverse D.conjugate D.faithful).comp D.hinj
  apply (show Function.LeftInverse F.compress F.extend from F.compress_extend).injective
  apply inj
  rw [map_zero, map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp zeroTrace)

/-- The Jacobson radical of a rationalized integral summand vanishes.
Only the ambient variety needs a Rosati involution. -/
theorem semisimple_of_zarhin (D : BettiComparison S N) (F : ZarhinFactor R S)
    (f : R →+* A) (inj : Function.Injective f)
    (den : ∀ x : A, ∃ n : ℕ, 0 < n ∧ ∃ r : R, f r = n • x) : IsSemisimpleRing A := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply bot_unique
  intro x hx
  change x = 0
  obtain ⟨n, hn, r, hr⟩ := den x
  have hfr : f r ∈ Ring.jacobson A := by
    rw [hr]
    exact (Ring.jacobson A).nsmul_mem hx n
  have nil (y : R) : IsNilpotent (y*r) := by
    have hj : f (y*r) ∈ Ring.jacobson A := by
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ hfr
    obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson A
    have h := Ideal.pow_mem_pow hj m
    rw [hm] at h
    exact ⟨m, inj (by rw [map_pow, map_zero]; exact h)⟩
  rw [corner_zero D F r (nil _), map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hr
  exact (smul_eq_zero.mp hr.symm).resolve_left (by exact_mod_cast hn.ne')

end Q473.PolarBridge
