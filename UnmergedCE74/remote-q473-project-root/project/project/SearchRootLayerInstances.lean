import CommonLayerCount
namespace Q473Plus.Effect.FiniteProof
variable {I : Type} (J : I → Type) (D : ℕ)
set_option synthInstance.maxSize 5000

def layerDecidableEq [DecidableEq I] [dj : ∀ i, DecidableEq (J i)] :
    DecidableEq (LayerNode J D) := by
  letI : ∀ x : I × Fin D, DecidableEq (LayerTables J x) := fun x => by
    letI : DecidableEq (J x.1) := dj x.1
    unfold LayerTables RootTables RootWidth Extend19.EquationCode
    infer_instance
  unfold LayerNode
  infer_instance

def layerEncodable [Encodable I] [ej : ∀ i, Encodable (J i)] :
    Encodable (LayerNode J D) := by
  letI : ∀ x : I × Fin D, Encodable (LayerTables J x) := fun x => by
    letI : Encodable (J x.1) := ej x.1
    unfold LayerTables RootTables RootWidth Extend19.EquationCode
    infer_instance
  unfold LayerNode
  infer_instance

#print axioms layerDecidableEq
#print axioms layerEncodable
end Q473Plus.Effect.FiniteProof
