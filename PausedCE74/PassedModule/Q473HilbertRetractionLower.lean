import Q473HilbertCoordinateRetraction
namespace Q473Plus.Effect.Payload

theorem hilbertRetractionLower473 {K E : Type} [Field K] [Field E] [Algebra K E]
    {d : ℕ} (z : Fin d → E) (A : Subalgebra K E) (hz : ∀ i, z i ∈ A)
    (r : A →ₐ[K] MvPolynomial (Fin d) K)
    (hr : ∀ i, r ⟨z i, hz i⟩ = MvPolynomial.X i) :
    (d : Cardinal) ≤ Algebra.trdeg K E := by
  have independent := hilbertCoordinateRetraction473 z A hz r hr
  simpa using independent.cardinalMk_le_trdeg

#print axioms hilbertRetractionLower473
end Q473Plus.Effect.Payload
