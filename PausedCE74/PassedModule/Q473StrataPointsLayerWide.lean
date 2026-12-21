import Q473StrataRecursionWideNormalLeaf
namespace Q473Plus.Effect.FiniteProof
open Leaf19 Extend19 Payload
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}

    {limit : ℕ × ℕ}

theorem pointsLayerWideNormalLeaf (x : I × Fin D) (a : LayerTables J x)
    (normal : ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1),
      ∃ n : ℕ, ∃ std : Fin n → Option (J x.1 × Fin (x.2.val+1)) →₀ ℕ,
      ∀ p : MvPolynomial (Option (J x.1 × Fin (x.2.val+1))) (AlgebraicClosure (F a.1)),
      ∃ c : Fin n → AlgebraicClosure (F a.1),
      p - (∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (std j) 1) ∈
        Ideal.span (fibre_equations
          (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)) :
    Preparation (rootCheck entry (wideRules J D (wideInsideCheck J D eB eX F cs f N z P rep) cross))
      good rank limit (.inr ⟨.inl x,a⟩) := by
  apply recursionWideNormalLeaf F J D cs f N eB eX z P rep (.inl x) a
  intro y L _
  exact normal y

#print axioms pointsLayerWideNormalLeaf
end Q473Plus.Effect.FiniteProof
