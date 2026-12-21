import InnerPathChartCoords56
import AtlasStrat23Occurs
namespace Q473Plus.Effect.FiniteProof
open Extend19 Payload
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem innerPathWideReverse56 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (m : ℕ)
    (hm : (Strat23Support.tableFamily J F cs f N a).occurs m) :
    wideOccurs J F cs f N a m := by
  classical
  by_cases pos : 0 < m
  · let E := a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1))
    let G := a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))
    obtain ⟨b,hb,⟨s⟩⟩ := (Strat23Support.chart_occurs E G.prod pos).mp hm
    obtain ⟨u,v,hv⟩ := Strat22.innerPathChartCoords56 E G b hb
    refine ⟨u,Finset.univ.map (s.trans v),by simp,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact hv (s i)
  · have hzero := Nat.eq_zero_of_not_pos pos
    subst m
    exact ⟨fun _ => 0,∅,rfl,by simp⟩

#print axioms innerPathWideReverse56
end Q473Plus.Effect.FiniteProof
