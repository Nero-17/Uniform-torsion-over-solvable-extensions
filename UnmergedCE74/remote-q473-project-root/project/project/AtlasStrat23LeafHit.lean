import SearchLeaf19Wide

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload

theorem wideRestrictedLeafHit {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (x : WidthKey I D) (n : ℕ)
    (E G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (finite : ∀ a : Fin (p x) → AlgebraicClosure (F n),
      Finite {v : Fin (r x) → AlgebraicClosure (F n) //
        holds id (tableQuery (layerCoeff F cs f N n) (eB x) (eX x) E (q :: G))
          (Sum.elim v a)}) :
    ∃ d, wideInsideCheck J D eB eX F cs f N z P rep x (n,E,q :: G) (.leaf d) 0 = true := by
  have correct : ∀ u, fieldDecision decideAtlas (z n) (P n) (rep n) u = true ↔
      Atlas.Query.holds id u (Empty.elim : Empty → AlgebraicClosure (F n)) :=
    fieldDecision_correct decideAtlas _ _ _ decideAtlas_correct
  exact geometric_leaf _ finite _ correct

#print axioms wideRestrictedLeafHit
end Q473Plus.Effect.FiniteProof.Leaf19
