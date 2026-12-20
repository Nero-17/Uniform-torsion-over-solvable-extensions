import SearchLeaf19Scoped
import CommonLayerCount

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)]
    (D : ℕ) {r : I × Fin D → ℕ}
    (e : ∀ x : I × Fin D, J x.1 × Fin (x.2.val+1) ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

def insideCheck (x : I × Fin D) :
    LayerTables J x → Instruction (LayerTables J x) → ℕ → Bool :=
  scopedCheck (Equiv.refl _) (e x) (fun a : LayerTables J x => a.2.1) (fun a => a.2.2)
    F cs f N Prod.fst z P rep

theorem insideSafe (x : I × Fin D) (a : LayerTables J x) (u : Instruction (LayerTables J x))
    (t : ℕ) (h : insideCheck J D e F cs f N z P rep x a u t = true)
    (k : ℕ) (hk : layerTablesOcc J F cs f N x a k) :
    sampleCheck (layerTablesOcc J F cs f N x) k u :=
  scopedSafe (Equiv.refl _) (e x) (fun y : LayerTables J x => y.2.1) (fun y => y.2.2)
    F cs f N Prod.fst z P rep a u t h k hk

#print axioms insideSafe
end Q473Plus.Effect.FiniteProof.Leaf19
