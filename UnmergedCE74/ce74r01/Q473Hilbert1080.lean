import SearchRootEncoded
import SearchRootReverse

namespace Q473Plus.Effect.FiniteProof
open Extend19 Degree

/-- Keep the same chart, separable parameter and finite sample in both directions. -/
theorem encodedSample1080 {I K : Type} [Field K] [CharZero K]
    {D : ℕ} (J : I → Type) (E : ∀ i, List (EquationCode (J i)))
    (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (nat sgn : ℕ → ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (hn : ∀ i, c (nat i) = i)
    (hs : ∀ i, c (sgn i) = (-1)^i) (i : I) (j : Fin D)
    (a : Fin (j.val + 1) → K) (s : Finset (J i × Fin (j.val + 1) → K)) :
    (∀ x ∈ s, satisfies
      ((encodeRoot J E mul nat sgn (i,j)).1.map (decodeEquation c))
      ((encodeRoot J E mul nat sgn (i,j)).2.map (decodeEquation c)) (Sum.elim a x)) ↔
    ∀ x ∈ s, MvPolynomial.aeval (Sum.elim a x) (separableOpen K (J i) (j.val + 1)) ≠ 0 ∧
      ∀ F ∈ (E i).map (decodeEquation c), ∀ t : Fin (j.val + 1),
        MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue (j.val + 1) F).coeff t.val) = 0 := by
  simp only [encodeRoot, List.map_cons, List.map_nil,
    decodeEquationsU c mul (nat 1) (sgn 1) (j.val + 1) hm
      (by simp [hn]) (by simp [hs]), decodeOpenU c mul nat sgn hm hn hs,
    rootEquations_iff]

#print axioms encodedSample1080
end Q473Plus.Effect.FiniteProof
