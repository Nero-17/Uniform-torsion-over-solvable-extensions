import Q473StrataOpenMap24
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K B T : Type} [Field K]

private theorem unitOfMappedProduct92 {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    (m : R →+* S) (f : A →+* R) (x : R) (q g : A)
    (rel : m (x * f (q * g) - 1) = 0) : IsUnit (m (f q)) := by
  rw [map_sub, map_one, sub_eq_zero, map_mul m, map_mul f, map_mul m] at rel
  have h : m (f q) * (m x * m (f g)) = 1 := by
    rw [mul_left_comm]
    exact rel
  exact ⟨⟨_, _, h, (mul_comm _ _).trans h⟩, rfl⟩

theorem chartOpenUnit24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    IsUnit (chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (rename some q))) := by
  rw [chartOpenMap_rename24]
  let m := Ideal.Quotient.mk (chartIdeal E (q*g))
  have rel : m (X none * rename some (q*g) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  exact unitOfMappedProduct92 m
    (rename (some : B ⊕ T → Option (B ⊕ T)) : MvPolynomial (B ⊕ T) K →ₐ[K]
      MvPolynomial (Option (B ⊕ T)) K).toRingHom (X none) q g rel

theorem chartOpenMap_some24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K)
    (i : B ⊕ T) :
    chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X (some i))) =
      Ideal.Quotient.mk (chartIdeal E (q*g)) (X (some i)) := by
  simpa only [rename_X] using chartOpenMap_rename24 E q g (X i)

#print axioms chartOpenUnit24
end Q473Plus.Effect.FiniteProof.Strat23Support

