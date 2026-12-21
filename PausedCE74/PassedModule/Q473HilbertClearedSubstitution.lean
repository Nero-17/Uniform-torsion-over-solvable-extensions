import Q473HilbertBranchOpenFraction
namespace Q473Plus.Effect.Payload
variable {K R A : Type} [Field K] [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra K A]
    {g : R} [IsLocalization.Away g A] {d : ℕ}

theorem hilbertNumeratorZero473 (hg : g ≠ 0)
    (f : MvPolynomial (Fin d) K →ₐ[K] A)
    (q : MvPolynomial (Fin d) K) (n : ℕ) (b : R)
    (hb : algebraMap R A b = (algebraMap R A g) ^ n * f q) :
    f q = 0 ↔ b = 0 := by
  have inj := hilbertAwayInjective473 (A := A) g hg
  have hn : algebraMap R A g ≠ 0 := fun h => hg (inj (h.trans (map_zero _).symm))
  constructor
  · intro hq
    apply inj
    rw [hb, hq, mul_zero, map_zero]
  · intro hzero
    rw [hzero, map_zero] at hb
    exact (mul_eq_zero.mp hb.symm).resolve_left (pow_ne_zero n hn)

end Q473Plus.Effect.Payload
