import Q473HilbertRangeCoordinates
namespace Q473Plus.Effect.Payload
variable {K E A : Type} [Field K] [Field E] [CommRing A] [Algebra K A] [Algebra K E]
    {d : ℕ}

theorem hilbertRangeRetraction473 (f : A →ₐ[K] E) (hf : Function.Injective f)
    (z : Fin d → A) (r : A →ₐ[K] MvPolynomial (Fin d) K)
    (hr : ∀ i, r (z i) = MvPolynomial.X i) :
    ∃ s : f.range →ₐ[K] MvPolynomial (Fin d) K,
      ∀ i, s ⟨f (z i), hilbertRangeCoordinates473 f z i⟩ = MvPolynomial.X i := by
  let e : A ≃ₐ[K] f.range := AlgEquiv.ofInjective f hf
  refine ⟨r.comp e.symm.toAlgHom, ?_⟩
  intro i
  have he : (⟨f (z i), hilbertRangeCoordinates473 f z i⟩ : f.range) = e (z i) := by
    apply Subtype.ext
    rfl
  rw [he]
  change r (e.symm (e (z i))) = _
  rw [e.symm_apply_apply, hr]

end Q473Plus.Effect.Payload
