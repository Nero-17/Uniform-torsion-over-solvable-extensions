import InnerPathChartPoints55

namespace Q473Plus.Effect.FiniteProof
open Extend19 Payload
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem innerPathWidePoints55 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (m : ℕ) (pos : 0 < m) (hm : wideOccurs J F cs f N a m) :
    (Strat23Support.tableFamily J F cs f N a).occurs m := by
  obtain ⟨u,s,rfl,sat⟩ := hm
  exact (Strat23Support.chart_occurs
    (a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1)))
    (a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))).prod pos).mpr
      (Strat22.innerPathChartPoints55 _ (a.2.2.2.map
        (decodeEquation (layerCoeff F cs f N a.2.1))) u s sat)

#print axioms innerPathWidePoints55
end Q473Plus.Effect.FiniteProof
