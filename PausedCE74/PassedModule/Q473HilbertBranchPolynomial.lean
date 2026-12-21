import Q473HilbertRangeCertificate
namespace Q473Plus.Effect.Payload
theorem hilbertBranchPolynomial473 {K E : Type} [Field K] [Field E] [Algebra K E]
    {d : ℕ} (f : MvPolynomial (Fin d) K →ₐ[K] E) (hf : Function.Injective f) :
    ∃ (z : Fin d → E) (A : Subalgebra K E) (hz : ∀ i, z i ∈ A)
      (r : A →ₐ[K] MvPolynomial (Fin d) K), ∀ i, r ⟨z i, hz i⟩ = MvPolynomial.X i := by
  exact hilbertRangeSection473 f hf (fun i : Fin d => MvPolynomial.X i)
    (AlgHom.id K (MvPolynomial (Fin d) K)) (fun _ => rfl)

end Q473Plus.Effect.Payload
