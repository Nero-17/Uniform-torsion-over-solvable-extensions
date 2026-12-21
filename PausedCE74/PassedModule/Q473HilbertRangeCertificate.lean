import Q473HilbertRangeRetraction
namespace Q473Plus.Effect.Payload
theorem hilbertRangeSection473
    {K E A : Type} [Field K] [Field E] [CommRing A]
    [Algebra K A] [Algebra K E] {d : ℕ}
    (f : A →ₐ[K] E) (hf : Function.Injective f)
    (z : Fin d → A) (r : A →ₐ[K] MvPolynomial (Fin d) K)
    (hr : ∀ i, r (z i) = MvPolynomial.X i) :
    ∃ (w : Fin d → E) (B : Subalgebra K E) (hw : ∀ i, w i ∈ B)
      (s : B →ₐ[K] MvPolynomial (Fin d) K),
      ∀ i, s ⟨w i, hw i⟩ = MvPolynomial.X i := by
  obtain ⟨s, hs⟩ := hilbertRangeRetraction473 f hf z r hr
  exact ⟨fun i => f (z i), f.range, hilbertRangeCoordinates473 f z, s, hs⟩

end Q473Plus.Effect.Payload
