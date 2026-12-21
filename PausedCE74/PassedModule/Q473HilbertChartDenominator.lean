import Q473HilbertBranchOpenFraction
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertBranchDenominator473 (I : Ideal R) (g : R) (hg : g ∉ I) :
    Ideal.Quotient.mk I g ≠ 0 :=
  fun h => hg (Ideal.Quotient.eq_zero_iff_mem.mp h)

theorem hilbertBranchOpenInjective473 (I : Ideal R) [I.IsPrime] (g : R) (hg : g ∉ I)
    {A : Type} [CommRing A] [Algebra (R ⧸ I) A]
    [IsLocalization.Away (Ideal.Quotient.mk I g) A] :
    Function.Injective (algebraMap (R ⧸ I) A) :=
  hilbertAwayInjective473 _ (hilbertBranchDenominator473 I g hg)

end Q473Plus.Effect.Payload
