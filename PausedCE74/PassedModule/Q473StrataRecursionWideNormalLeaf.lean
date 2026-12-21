import Q473StrataRecursionWideFiniteLeaf
import Q473StrataPointsWideCertificate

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

theorem recursionWideNormalLeaf (x : WidthKey I D) (a : wideTables J x)
    (cert : ∀ y : baseIndex x → AlgebraicClosure (F a.1),
      let L := Ideal.span (fibre_equations
        (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)
      L ≠ ⊤ → ∃ n : ℕ, ∃ std : Fin n → Option (pointIndex J x) →₀ ℕ,
        ∀ q : MvPolynomial (Option (pointIndex J x)) (AlgebraicClosure (F a.1)),
          ∃ c : Fin n → AlgebraicClosure (F a.1),
            q - (∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (std j) 1) ∈ L) :
    Preparation (rootCheck entry (wideRules J D (wideInsideCheck J D eB eX F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply recursionWideFiniteLeaf F J D cs f N eB eX z P rep x a
  intro y L proper
  obtain ⟨n,std,normal⟩ := cert y proper
  letI : Finite (pointIndex J x) := Finite.of_injective _ (eX x).injective
  exact ⟨n,Leaf19.normalFormSurjectionWide L n std normal⟩

#print axioms recursionWideNormalLeaf
end Q473Plus.Effect.FiniteProof
