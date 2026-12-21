import Q473HilbertBranchPolynomial
namespace Q473Plus.Effect.Payload
variable {K E : Type} [Field K] [Field E] [Algebra K E] {d : ℕ}
variable {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra K R]
    [Algebra R F] [IsFractionRing R F] [Algebra K F] [IsScalarTower K R F]

theorem hilbertAffinePolynomialMap473 (f : MvPolynomial (Fin d) K →ₐ[K] R)
    (hf : Function.Injective f) :
    Function.Injective ((IsScalarTower.toAlgHom K R F).comp f) :=
  (IsFractionRing.injective R F).comp hf

end Q473Plus.Effect.Payload
