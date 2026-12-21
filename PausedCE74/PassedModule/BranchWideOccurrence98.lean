import CommonWide
import SearchLift19Wide
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19
open scoped Classical
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem branchWideOccurrence98 (a : wideNode J D) :
    wideOccurs J F cs f N a =
    tableOcc (layerCoeff F cs f N a.2.1) a.2.2.1 a.2.2.2 := by
  rfl

theorem branchWideZero98 (a : wideNode J D) : wideOccurs J F cs f N a 0 := by
  rw [branchWideOccurrence98]
  exact ⟨fun _ => 0,∅,rfl,by simp⟩

#print axioms branchWideOccurrence98
end Q473Plus.Effect.FiniteProof
