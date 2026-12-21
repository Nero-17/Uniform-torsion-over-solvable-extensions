import Legendre473SumPairOpen

noncomputable section
namespace Q473.Legendre473

theorem inverse_denominator_ne {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (a b c d : R) (hc : c^2 = a*(a-1)*(a-3)) (hx : b = a) (hy : d = -c) :
    d - c ≠ 0 ∨ cubicDifference a b ≠ 0 := by
  subst b
  subst d
  by_cases h : -c - c = 0
  · right
    have h2 : (2 : R) * c = 0 := by linear_combination -h
    have hz : c = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
    have hr := hc.symm
    simp only [mul_eq_zero, sub_eq_zero] at hr
    rw [cubicDifference_diag]
    rcases hr with (rfl | rfl) | rfl <;> norm_num
  · exact Or.inl h

theorem inverse_pair_units {L : Type} [Field L] [Algebra ℚ L] [CharZero L]
    (p q : Chart false →ₐ[ℚ] L)
    (hx : q (x false) = p (x false)) (hy : q (y false) = -p (y false)) :
    IsUnit (q (y false) - p (y false)) ∨
      IsUnit (cubicDifference (p (x false)) (q (x false))) := by
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  exact inverse_denominator_ne _ _ _ _ (finite_relation p) hx hy

def inversePairDelta : sumPairRing := sumPairRight (y false) - sumPairLeft (y false)
def inversePairCubic : sumPairRing :=
  cubicDifference (sumPairLeft (x false)) (sumPairRight (x false))
def inversePairDX : sumPairRing := sumPairRight (x false) - sumPairLeft (x false)

private theorem inverse_chart_denominator_ne {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℚ A] (p q : Chart false →ₐ[ℚ] A)
    (hx : q (x false) = p (x false)) (hy : q (y false) = -p (y false)) :
    q (y false) - p (y false) ≠ 0 ∨
      cubicDifference (p (x false)) (q (x false)) ≠ 0 := by
  letI : CharZero A := by
    constructor
    intro m n h
    apply (Nat.cast_injective (R := ℚ))
    apply (algebraMap ℚ A).injective
    simpa only [map_natCast] using h
  exact inverse_denominator_ne _ _ _ _ (finite_relation p) hx hy

open scoped Ideal.Quotient

private theorem primeReduction473 {R : Type} [CommRing R] [Algebra ℚ R]
    (P : PrimeSpectrum R) :
    ∃ A : Type, ∃ _ : CommRing A, ∃ _ : Algebra ℚ A, ∃ _ : IsDomain A,
      ∃ f : R →ₐ[ℚ] A, ∀ z ∈ P.asIdeal, f z = 0 := by
  letI : P.asIdeal.IsPrime := P.isPrime
  refine ⟨R ⧸ P.asIdeal, inferInstance, inferInstance, inferInstance,
    Ideal.Quotient.mkₐ ℚ P.asIdeal, ?_⟩
  intro z hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

private theorem mapCubicDifference473 {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (a b : R) :
    f (a^2+a*b+b^2-4*(a+b)+3) =
      (f a)^2+f a*f b+(f b)^2-4*(f a+f b)+3 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem finite_pair_principal_cover (P : PrimeSpectrum sumPairRing) :
    P ∈ PrimeSpectrum.basicOpen inversePairDX ∨ P ∈ PrimeSpectrum.basicOpen sumPairDen ∨
    P ∈ PrimeSpectrum.basicOpen inversePairDelta ∨ P ∈ PrimeSpectrum.basicOpen inversePairCubic := by
  obtain ⟨A, instR, instA, instD, f, kill⟩ := primeReduction473 (R := sumPairRing) P
  let p := f.comp sumPairLeft
  let q := f.comp sumPairRight
  change inversePairDX ∉ P.asIdeal ∨ sumPairDen ∉ P.asIdeal ∨
    inversePairDelta ∉ P.asIdeal ∨ inversePairCubic ∉ P.asIdeal
  by_cases hx : inversePairDX ∈ P.asIdeal
  · right
    by_cases hy : sumPairDen ∈ P.asIdeal
    · right
      have dx := kill _ hx
      have sy := kill _ hy
      rw [inversePairDX, map_sub, sub_eq_zero] at dx
      rw [sumPairDen, map_add, add_comm, add_eq_zero_iff_eq_neg] at sy
      rcases inverse_chart_denominator_ne p q dx sy with h | h
      · left
        intro hm
        have hz := kill _ hm
        rw [inversePairDelta, map_sub] at hz
        exact h hz
      · right
        intro hm
        have hz := kill _ hm
        have he := mapCubicDifference473 f.toRingHom
          (sumPairLeft (x false)) (sumPairRight (x false))
        apply h
        exact he.symm.trans hz
    · exact Or.inl hy
  · exact Or.inl hx

end Q473.Legendre473
