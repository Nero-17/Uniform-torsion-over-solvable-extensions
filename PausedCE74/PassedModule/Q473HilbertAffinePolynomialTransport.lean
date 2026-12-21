import Q473HilbertAffinePolynomialMap
namespace Q473Plus.Effect.Payload
variable {K E : Type} [Field K] [Field E] [Algebra K E] {d : ℕ}
variable {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra K R]
    [Algebra R F] [IsFractionRing R F] [Algebra K F] [IsScalarTower K R F]

theorem hilbertAffinePolynomialTransport473 (f : MvPolynomial (Fin d) K →ₐ[K] R)
    (hf : Function.Injective f) (e : F ≃ₐ[K] E) :
    ∃ h : MvPolynomial (Fin d) K →ₐ[K] E, Function.Injective h ∧
      ∀ i, h (MvPolynomial.X i) = e (algebraMap R F (f (MvPolynomial.X i))) := by
  refine ⟨e.toAlgHom.comp ((IsScalarTower.toAlgHom K R F).comp f), ?_, fun _ => rfl⟩
  exact e.injective.comp (hilbertAffinePolynomialMap473 (F := F) f hf)

end Q473Plus.Effect.Payload
