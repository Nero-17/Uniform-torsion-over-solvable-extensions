import SearchRootOccurs

namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19

theorem polarCutExtension298 {K L J : Type} [Field K] [Field L] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ) (f : K →+* L)
    (a : Fin d → K) (x : J × Fin d → K)
    (h : satisfies (rootEquations E d) [separableOpen K J d] (Sum.elim a x)) :
    satisfies ((rootEquations E d).map (MvPolynomial.map f))
      [MvPolynomial.map f (separableOpen K J d)] (Sum.elim (f ∘ a) (f ∘ x)) := by
  have he : Sum.elim (f ∘ a) (f ∘ x) = coords f (Sum.elim a x) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact preserve f (rootEquations E d) [separableOpen K J d] _ h

#print axioms polarCutExtension298
end Q473Plus.Effect.Degree
