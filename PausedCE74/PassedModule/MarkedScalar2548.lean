import MarkedGraded2548
namespace Q473.Kummer473
theorem markedScalar2548 {R : Type*} [CommRing R] (J : Ideal R)
    (n : ℕ) (a b x : R) (hab : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b)
    (hx : x ∈ J ^ n) :
    Ideal.Quotient.mk (J ^ (n + 1)) (a * x) =
      Ideal.Quotient.mk (J ^ (n + 1)) (b * x) := by
  have h : a - b ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, hab, sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub, ← sub_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_succ']
  exact Ideal.mul_mem_mul h hx

theorem markedGradedScalar2548 {R : Type*} [CommRing R] (I : Ideal R)
    (E : R) (he : E * (1 - E) ∈ I) (n : ℕ) :
    let J := I ⊔ Ideal.span {1 - E}
    ∀ x ∈ J ^ n, ∃ y ∈ I ^ n, ∀ a b : R,
      Ideal.Quotient.mk J a = Ideal.Quotient.mk J b →
      Ideal.Quotient.mk (J ^ (n + 1)) (a * x) =
        Ideal.Quotient.mk (J ^ (n + 1)) (b * y) := by
  intro J x hx
  obtain ⟨y, hy, hxy⟩ := (markedLift2548 I E he n).1 x hx
  refine ⟨y, hy, ?_⟩
  intro a b hab
  rw [markedScalar2548 J n a b x hab hx, map_mul, map_mul,
    show Ideal.Quotient.mk (J ^ (n + 1)) x =
      Ideal.Quotient.mk (J ^ (n + 1)) y from Ideal.Quotient.eq.mpr hxy]
end Q473.Kummer473
