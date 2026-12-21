import Q473HilbertBranchOpenFraction
namespace Q473Plus.Effect.Payload
variable {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    (g : R) [IsLocalization.Away g A]

theorem hilbertAwayCoordinates473 (hg : g ≠ 0) {K E : Type} [Field K] [Field E]
    [Algebra K R] [Algebra K A] [IsScalarTower K R A] [Algebra K E]
    [Algebra A E] [IsFractionRing A E] [IsScalarTower K A E]
    {d : ℕ} (f : MvPolynomial (Fin d) K →ₐ[K] R) (hf : Function.Injective f) :
    Function.Injective ((IsScalarTower.toAlgHom K A E).comp
      ((IsScalarTower.toAlgHom K R A).comp f)) :=
  (IsFractionRing.injective A E).comp ((hilbertAwayInjective473 (A := A) g hg).comp hf)

end Q473Plus.Effect.Payload
