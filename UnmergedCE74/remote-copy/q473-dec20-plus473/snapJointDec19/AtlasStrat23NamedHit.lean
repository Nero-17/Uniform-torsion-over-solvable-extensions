import AtlasStrat23DenomCode
import AtlasStrat23LeafHit

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload

theorem wideNamedLeafHit {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (x : WidthKey I D) (n : ℕ)
    (E G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (surj : Function.Surjective (layerCoeff F cs f N n))
    (nz : MvPolynomial (baseIndex x) (F n) → Prop)
    (finite : ∃ s : MvPolynomial (baseIndex x) (F n), nz s ∧
      ∀ q : EquationCode (baseIndex x ⊕ pointIndex J x),
      decodeEquation (layerCoeff F cs f N n) q =
        MvPolynomial.rename (Sum.inl : baseIndex x → baseIndex x ⊕ pointIndex J x) s →
      ∀ (Ω : Type) [Field Ω] [Algebra (F n) Ω] (a : Fin (p x) → Ω),
      Finite {v : Fin (r x) → Ω // holds id
        (tableQuery (layerCoeff F cs f N n) (eB x) (eX x) E (q :: G)) (Sum.elim v a)}) :
    ∃ (s : MvPolynomial (baseIndex x) (F n)) (q : EquationCode (baseIndex x ⊕ pointIndex J x)),
      nz s ∧ decodeEquation (layerCoeff F cs f N n) q =
        MvPolynomial.rename (Sum.inl : baseIndex x → baseIndex x ⊕ pointIndex J x) s ∧
      ∃ d, wideInsideCheck J D eB eX F cs f N z P rep x (n,E,q :: G) (.leaf d) 0 = true := by
  obtain ⟨s, hs, bound⟩ := finite
  obtain ⟨q, code⟩ := baseDenomCode (pointIndex J x) _ surj s
  exact ⟨s, q, hs, code, wideRestrictedLeafHit J D eB eX F cs f N z P rep x n E G q
    (bound q code (AlgebraicClosure (F n)))⟩

#print axioms wideNamedLeafHit
end Q473Plus.Effect.FiniteProof.Leaf19
