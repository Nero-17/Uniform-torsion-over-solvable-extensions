import CommonScopedCheck
import CommonDispatchedCount

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι] [Encodable β] [Encodable ι]
    (eqs neq : α → List (EquationCode (β ⊕ ι))) (N : ℕ → ℕ) (layer : α → ℕ)
    (leaf : α → ℕ → Bool)

def layerWithLeaf (a : α) (u : Instruction α) (t : ℕ) : Bool :=
  match u with
  | .leaf b => leaf a b
  | _ => layerCheck eqs neq N layer a u t

theorem layerWithLeaf_sound (F : ℕ → Type) [∀ n, Field (F n)]
    (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1))
    (sound : ∀ a b, leaf a b = true → ∀ k, layerOccurs eqs neq F c f N layer a k → k ≤ b)
    (a : α) (u : Instruction α) (t : ℕ) (h : layerWithLeaf eqs neq N layer leaf a u t = true)
    (k : ℕ) (hk : layerOccurs eqs neq F c f N layer a k) :
    sampleCheck (layerOccurs eqs neq F c f N layer) k u := by
  unfold layerWithLeaf at h
  split at h
  · exact sound a _ h k hk
  · exact layerCheckSound eqs neq F c f N layer a u t h k hk

#print axioms layerWithLeaf_sound
end Q473Plus.Effect.FiniteProof.Leaf19
