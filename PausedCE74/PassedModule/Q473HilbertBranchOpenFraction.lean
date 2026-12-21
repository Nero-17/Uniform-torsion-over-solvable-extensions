import Q473HilbertAffinePolynomialMap
namespace Q473Plus.Effect.Payload
variable {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    (g : R) [IsLocalization.Away g A]

include g in
theorem hilbertAwayInjective473 (hg : g ≠ 0) :
    Function.Injective (algebraMap R A) := by
  apply IsLocalization.injective A (M := Submonoid.powers g)
  rintro x ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hg)

end Q473Plus.Effect.Payload
