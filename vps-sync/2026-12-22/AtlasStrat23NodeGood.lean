import AtlasStrat23ConsGood
import CommonChartGood

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Strat22 Extend19 Leaf19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem nodeConsGood (x : WidthKey I D) [Finite (baseIndex x)] [Finite (pointIndex J x)]
    (a : wideTables J x)
    (q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (p : Good (tableFamily J F cs f N (D := D) ⟨x,a⟩)) :
    Good (tableFamily J F cs f N (D := D) ⟨x,a.1,q :: a.2.1,a.2.2⟩) := by
  have h := closedConsFibre (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (decodeEquation (layerCoeff F cs f N a.1) q)
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod p
  exact chartGood _ _ h

#print axioms nodeConsGood
end Q473Plus.Effect.FiniteProof.Strat23Support
