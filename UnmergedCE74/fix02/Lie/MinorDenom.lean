import ExactJoinLie19Generic

namespace Q473Plus.Lie.Grid
open MvPolynomial

/-- CE74 2108–2116. Transfer the full finite family with one common
quadratic witness denominator. Both evaluation maps include the same
integral witness coordinates. -/
theorem minorDenom_transfer {σ ι R : Type} [CommRing R] [IsDomain R]
    (F : Finset ι) (P : ι → MvPolynomial σ ℤ)
    (x y : MvPolynomial σ ℤ →+* R) (u v : ι → R)
    (p : R) (hp : p ≠ 0) (c t s : ℕ) (hs : s ≤ c * (t + 1))
    (near : ∀ j, p ^ (20 * (c * (t + 1))) ∣ x (X j) - y (X j))
    (clearX : ∀ i ∈ F, x (P i) = p ^ (2*s) * u i)
    (clearY : ∀ i ∈ F, y (P i) = p ^ (2*s) * v i) :
    ∀ i ∈ F, p ^ (20 * (c * (t + 1)) - 2*s) ∣ u i - v i := by
  let I : Ideal R := Ideal.span ({p ^ (20 * (c * (t + 1)))} : Set R)
  have eq : (Ideal.Quotient.mk I).comp x = (Ideal.Quotient.mk I).comp y := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      change Ideal.Quotient.mk I (x (X j)) = Ideal.Quotient.mk I (y (X j))
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr (near j)
  intro i hi
  have he : Ideal.Quotient.mk I (x (P i)) = Ideal.Quotient.mk I (y (P i)) :=
    DFunLike.congr_fun eq (P i)
  rw [Ideal.Quotient.eq] at he
  have hd : p ^ (20 * (c * (t + 1))) ∣ x (P i) - y (P i) :=
    Ideal.mem_span_singleton.mp he
  rw [clearX i hi, clearY i hi, ← mul_sub] at hd
  obtain ⟨z,hz⟩ := hd
  refine ⟨z, mul_left_cancel₀ (pow_ne_zero (2*s) hp) ?_⟩
  rw [hz, ← mul_assoc (p ^ (2*s)) (p ^ (20 * (c * (t+1)) - 2*s)) z, ← pow_add, Nat.add_sub_of_le (by omega : 2*s ≤ 20 * (c * (t+1)))]

end Q473Plus.Lie.Grid

