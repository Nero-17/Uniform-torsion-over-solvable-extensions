import CommonSpecialize
import Q473Plus.Effect.GeometricLive

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
  [Encodable L] [DecidableEq L] {b c : ℕ}

def liveParam (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b) :
    Query K (Fin c) := .some b (vanishes (H j))

theorem liveParam_spec (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (y : Fin c → L) :
    holds id (liveParam H j) (algebraMap L Ω ∘ y) ↔
      j ∈ liveIndices (fun a => (H a).map (specializeGraphParameter y)) := by
  simp only [liveParam, holds, vanishes_spec, liveIndices, Finset.mem_filter,
    Finset.mem_univ, true_and, nonemptyTest_geometric Ω]

#print axioms liveParam_spec
end Q473Plus.Effect.Atlas.Query
