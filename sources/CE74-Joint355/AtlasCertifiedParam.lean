import AtlasProjectiveParam
import AtlasJacobianParam

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload
variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    [IsAlgClosed Ω] [Encodable L] [DecidableEq L] [Infinite L] {b c : ℕ}
    (H : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (H j).length → Fin (H j).length → Fin (H j).length →
      Formula K (Fin b ⊕ Fin c))
    (C : ∀ j, Fin b → Fin (H j).length → Formula K (Fin b ⊕ Fin c))

def liveJacobianParam : Query K (Fin c) :=
  overlapConj 1 fun j => .imp (liveParam H j) (jacobianParam (H j) (G j) (B j) (C j))

theorem certifiedProjective_check (ref : SimmonsTowsner Ω)
    (solve : Query L Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds id q (Empty.elim : Empty → Ω))
    (i : Fin b) (y : Fin c → L)
    (cert : holds id (liveJacobianParam H G B C) (algebraMap L Ω ∘ y)) :
    holds id (projectiveParam H i) (algebraMap L Ω ∘ y) ↔
      i ∈ liveIndices (fun a => (H a).map (specializeGraphParameter y)) ∧
      ∃ t, equationAtlasCheck solve (fun a => (H a).map (specializeGraphParameter y)) t = true := by
  apply projectiveParam_check ref solve correct H i y
  intro j hj
  rw [liveJacobianParam, overlapConj_base] at cert
  exact jacobianParam_smooth (Ω := Ω) (H j) (G j) (B j) (C j) y
    (cert j ((liveParam_spec (Ω := Ω) H j y).mpr hj))

#print axioms certifiedProjective_check
end Q473Plus.Effect.Atlas.Query
