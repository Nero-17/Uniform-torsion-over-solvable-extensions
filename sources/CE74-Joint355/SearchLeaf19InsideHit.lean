import SearchLeaf19Inside
import SearchLeaf19TableFinite

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)]
    [∀ i, Finite (J i)] (D : ℕ) {r : I × Fin D → ℕ}
    (e : ∀ x : I × Fin D, J x.1 × Fin (x.2.val+1) ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

theorem insideHit (x : I × Fin D) (a : LayerTables J x)
    (dim : ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1), Ring.KrullDimLE 0
      (MvPolynomial (Option (J x.1 × Fin (x.2.val+1))) (AlgebraicClosure (F a.1)) ⧸
        Ideal.span (fibre_equations
          (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y))) :
    ∃ d, insideCheck J D e F cs f N z P rep x a (.leaf d) 0 = true := by
  have correct : ∀ q, fieldDecision decideAtlas (z a.1) (P a.1) (rep a.1) q = true ↔
      Atlas.Query.holds id q (Empty.elim : Empty → AlgebraicClosure (F a.1)) :=
    fieldDecision_correct decideAtlas _ _ _ decideAtlas_correct
  exact geometric_leaf _ (table_finite (layerCoeff F cs f N a.1) (Equiv.refl _)
    (e x) a.2.1 a.2.2 dim) _ correct

#print axioms insideHit
end Q473Plus.Effect.FiniteProof.Leaf19
