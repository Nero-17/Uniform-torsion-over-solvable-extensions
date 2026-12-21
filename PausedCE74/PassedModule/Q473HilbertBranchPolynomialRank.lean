import Q473HilbertAdjoinFromPolynomial
import Q473HilbertRetractionLower
namespace Q473Plus.Effect.Payload
variable {K E : Type} [Field K] [Field E] [Algebra K E] {d : ℕ}

theorem hilbertBranchPolynomialRank473 (f : MvPolynomial (Fin d) K →ₐ[K] E)
    (hf : Function.Injective f) : (d : Cardinal) ≤ Algebra.trdeg K E := by
  obtain ⟨z, r, hr⟩ := hilbertAdjoinFromPolynomial473 f hf
  exact hilbertRetractionLower473 z (Algebra.adjoin K (Set.range z))
    (fun i => Algebra.subset_adjoin (Set.mem_range_self i)) r hr

end Q473Plus.Effect.Payload
