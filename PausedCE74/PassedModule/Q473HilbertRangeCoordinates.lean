import Q473HilbertRetractionLower
namespace Q473Plus.Effect.Payload
variable {K E A : Type} [Field K] [Field E] [CommRing A] [Algebra K A] [Algebra K E]
    {d : ℕ}

theorem hilbertRangeCoordinates473 (f : A →ₐ[K] E) (z : Fin d → A) :
    ∀ i, f (z i) ∈ f.range := fun i => ⟨z i, rfl⟩

end Q473Plus.Effect.Payload
