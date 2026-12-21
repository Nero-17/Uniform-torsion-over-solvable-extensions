import Q473HilbertClearedSubstitution
namespace Q473Plus.Effect.Payload
variable {K R A : Type} [Field K] [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra K A]
    {g : R} [IsLocalization.Away g A] {d : ℕ}

theorem hilbertNumeratorInjection473 (hg : g ≠ 0)
    (f : MvPolynomial (Fin d) K →ₐ[K] A)
    (test : ∀ q, ∃ (n : ℕ) (b : R),
      algebraMap R A b = (algebraMap R A g) ^ n * f q ∧ (b = 0 → q = 0)) : Function.Injective f := by
  intro x y hxy
  obtain ⟨n, b, hb, htest⟩ := test (x - y)
  apply sub_eq_zero.mp
  apply htest
  apply (hilbertNumeratorZero473 hg f (x - y) n b hb).mp
  rw [map_sub, hxy, sub_self]

end Q473Plus.Effect.Payload
