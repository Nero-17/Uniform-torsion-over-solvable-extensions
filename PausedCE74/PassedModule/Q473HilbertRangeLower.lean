import Q473HilbertRangeRetraction
namespace Q473Plus.Effect.Payload
variable {K E A : Type} [Field K] [Field E] [CommRing A] [Algebra K A] [Algebra K E]
    {d : ℕ}

theorem hilbertRangeLower473 (f : A →ₐ[K] E) (hf : Function.Injective f)
    (z : Fin d → A) (r : A →ₐ[K] MvPolynomial (Fin d) K)
    (hr : ∀ i, r (z i) = MvPolynomial.X i) :
    (d : Cardinal) ≤ Algebra.trdeg K E := by
  obtain ⟨s, hs⟩ := hilbertRangeRetraction473 f hf z r hr
  exact hilbertRetractionLower473 (fun i => f (z i)) f.range
    (hilbertRangeCoordinates473 f z) s hs

#print axioms hilbertRangeLower473
end Q473Plus.Effect.Payload
