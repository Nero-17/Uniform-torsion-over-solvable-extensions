import Q473HilbertRangeCertificate
namespace Q473Plus.Effect.Payload
theorem hilbertBranchFromAdjoin473 {K E : Type} [Field K] [Field E] [Algebra K E]
    {d : ℕ} (z : Fin d → E)
    (r : Algebra.adjoin K (Set.range z) →ₐ[K] MvPolynomial (Fin d) K)
    (hr : ∀ i, r ⟨z i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = MvPolynomial.X i) :
    ∃ (w : Fin d → E) (B : Subalgebra K E) (hw : ∀ i, w i ∈ B)
      (s : B →ₐ[K] MvPolynomial (Fin d) K), ∀ i, s ⟨w i, hw i⟩ = MvPolynomial.X i := by
  exact ⟨z, Algebra.adjoin K (Set.range z), fun i => Algebra.subset_adjoin
    (Set.mem_range_self i), r, hr⟩

end Q473Plus.Effect.Payload
