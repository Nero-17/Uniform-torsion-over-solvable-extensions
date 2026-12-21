import Q473HilbertCoordinateSubstitution
import Q473HilbertGraphElimination
namespace Q473Plus.Effect.Payload
open MvPolynomial
theorem hilbertLeftGraphEquations473 {K J : Type} [Field K] {d : ℕ}
    (v : J → MvPolynomial (Fin d) K) :
    ∃ (ι : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d ⊕ J) K)
      (r : MvPolynomial (Fin d ⊕ J) K →ₐ[K] MvPolynomial (Fin d) K),
      (∀ i, ι (X i) = X (Sum.inl i)) ∧
      r.comp ι = AlgHom.id K (MvPolynomial (Fin d) K) ∧
      ∀ j, r (X (Sum.inr j) - ι (v j)) = 0 := by
  obtain ⟨ι, r, hι, hv, h⟩ := hilbertLeftSubstitution473 v
  refine ⟨ι, r, hι, h, ?_⟩
  intro j
  exact hilbertGraphEquation473 ι r v h hv j

end Q473Plus.Effect.Payload
