import CommonDispatchedCount
namespace Q473Plus.Effect.FiniteProof
open Extend19
variable {I : Type} (J : I → Type) {D : ℕ}
abbrev LayerTables (x : I × Fin D) := ℕ × RootTables J x
abbrev LayerNode (D : ℕ) := Σ x : I × Fin D, LayerTables J x
def startLayer (a : InputNode J D) : LayerNode J D := ⟨a.1,0,a.2⟩

variable [∀ i, DecidableEq (J i)] (F : ℕ → Type) [∀ n, Field (F n)]
    (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def layerTablesOcc (x : I × Fin D) : LayerTables J x → ℕ → Prop :=
  layerOccurs (fun a : LayerTables J x => a.2.1) (fun a => a.2.2) F c f N Prod.fst

def layerNodeOcc (a : LayerNode J D) := layerTablesOcc J F c f N a.1 a.2

theorem startLayerSound (c₀ : ℕ → F 0) (h : c 0 = scalarValue c₀)
    (a : InputNode J D) (m : ℕ) (ha : rootTableOccurs J (scalarValue c₀) a m) :
    layerNodeOcc J F c f N (startLayer J a) m := by
  rw [← h] at ha
  exact ha

#print axioms startLayerSound
end Q473Plus.Effect.FiniteProof