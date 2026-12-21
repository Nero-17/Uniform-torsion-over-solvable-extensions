import ActivePartition68
import SearchLeaf19Wide

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (w : WidthKey I D)

def activeWide68 (a : wideTables J w) (y : baseIndex w → AlgebraicClosure (F a.1))
    (x : pointIndex J w → AlgebraicClosure (F a.1)) : Prop :=
  onTable68 y x (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1)))

theorem widePartition68 (a : wideTables J w)
    (b q : EquationCode (baseIndex w ⊕ pointIndex J w))
    (y : baseIndex w → AlgebraicClosure (F a.1))
    (x : pointIndex J w → AlgebraicClosure (F a.1)) :
    let closed := activeWide68 J F cs f N w (a.1,q :: b :: a.2.1,a.2.2) y x
    let inside := activeWide68 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) y x
    let outside := activeWide68 J F cs f N w (a.1,a.2.1,b :: a.2.2) y x
    (activeWide68 J F cs f N w a y x ↔ closed ∨ inside ∨ outside) ∧
      ¬ (closed ∧ inside) ∧ ¬ (closed ∧ outside) ∧ ¬ (inside ∧ outside) := by
  exact samePointPartition68 y x
    (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1)))
    (decodeEquation (layerCoeff F cs f N a.1) b)
    (decodeEquation (layerCoeff F cs f N a.1) q)

#print axioms widePartition68
end Q473Plus.Effect.FiniteProof.Leaf19
