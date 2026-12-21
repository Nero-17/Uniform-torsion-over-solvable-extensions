import Q473HilbertAdjoinFromPolynomial
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertLeftSubstitution473 {J : Type} (v : J → MvPolynomial (Fin d) K) :
    ∃ (ι : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d ⊕ J) K)
      (r : MvPolynomial (Fin d ⊕ J) K →ₐ[K] MvPolynomial (Fin d) K),
      (∀ i, ι (X i) = X (Sum.inl i)) ∧ (∀ j, r (X (Sum.inr j)) = v j) ∧
      r.comp ι = AlgHom.id K _ := by
  let ι : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d ⊕ J) K :=
    aeval (fun i => X (Sum.inl i))
  let r : MvPolynomial (Fin d ⊕ J) K →ₐ[K] MvPolynomial (Fin d) K :=
    aeval (Sum.elim (fun i => X i) v)
  refine ⟨ι, r, ?_, ?_, ?_⟩
  · intro i
    simp [ι]
  · intro j
    simp [r]
  · ext i
    simp [ι, r]

end Q473Plus.Effect.Payload
