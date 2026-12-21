import ActiveInner90
import ActiveThree65
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (w : WidthKey I D) (a : wideTables J w)
    (b q : EquationCode (baseIndex w ⊕ pointIndex J w))
    (y : baseIndex w → AlgebraicClosure (F a.1))

theorem innerCard92
    (finite : Finite {x // activeWide68 J F cs f N w a y x}) :
    Finite {x // activeWide68 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) y x} ∧
    Nat.card {x // activeWide68 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) y x} ≤
      Nat.card {x // activeWide68 J F cs f N w a y x} := by
  letI := finite
  let e := innerEmbedding90 J F cs f N w a b q y
  exact ⟨Finite.of_injective e e.injective, Nat.card_le_card_of_injective e e.injective⟩

theorem widePrefixBound92 (m n r : ℕ)
    (closed : {x // activeWide68 J F cs f N w (a.1,q :: b :: a.2.1,a.2.2) y x} ↪ Fin m)
    (inside : {x // activeWide68 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) y x} ↪ Fin n)
    (outside : {x // activeWide68 J F cs f N w (a.1,a.2.1,b :: a.2.2) y x} ↪ Fin r) :
    Finite {x // activeWide68 J F cs f N w a y x} ∧
      Nat.card {x // activeWide68 J F cs f N w a y x} ≤ (m+n)+r := by
  exact activePrefixBound65 y
    (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1)))
    (decodeEquation (layerCoeff F cs f N a.1) b)
    (decodeEquation (layerCoeff F cs f N a.1) q) m n r closed inside outside

#print axioms innerCard92
#print axioms widePrefixBound92
end Q473Plus.Effect.FiniteProof.Leaf19
