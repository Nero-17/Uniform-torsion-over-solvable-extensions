import SamplesPolarDimTable317
import SearchLeaf19Wide

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query FiniteProof.Extend19 FiniteProof.Leaf19 MvPolynomial

theorem polarWideTable319 {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (x : WidthKey I D) [Finite (pointIndex J x)] (a : wideTables J x)
    (dim : wideTableZero J D F cs f N x a)
    (y : baseIndex x → AlgebraicClosure (F a.1)) :
    let S := fibre_equations
      (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
      (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y
    ∃ (n : ℕ) (v : Fin n → MvPolynomial (Option (pointIndex J x)) (AlgebraicClosure (F a.1)))
      (u : Fin n → AlgebraicClosure (F a.1))
      (c : Fin n → Option (pointIndex J x) → Fin n → AlgebraicClosure (F a.1)),
      (1 - ∑ i, u i • v i ∈ Ideal.span S) ∧
      ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ Ideal.span S := by
  exact polarDimTable317 _ (dim y)

#print axioms polarWideTable319
end Q473Plus.Effect.Payload
