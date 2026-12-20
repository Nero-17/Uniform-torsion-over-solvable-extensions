import AtlasLiveParam
import AtlasOverlapParam
import AtlasPairParam
import AtlasPrimeParam
import Q473Plus.Effect.EquationAtlasCheck

namespace Q473Plus.Effect.Atlas.Query
open Payload
variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    [IsAlgClosed Ω] [Encodable L] [DecidableEq L] {b c : ℕ}

def projectiveParam (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) (i : Fin b) :
    Query K (Fin c) :=
  .both (liveParam H i) (.both (overlapParam H) (.both (pairMeetingParam H)
    (overlapConj 1 fun j => .imp (liveParam H j) (paramPrime (H j)))))

set_option maxHeartbeats 3000000 in
theorem projectiveParam_check (ref : SimmonsTowsner Ω)
    (solve : Query L Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds id q (Empty.elim : Empty → Ω))
    (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) (i : Fin b) (y : Fin c → L)
    (sm : ∀ j ∈ liveIndices (fun a => (H a).map (specializeGraphParameter y)),
      Algebra.Smooth L (MvPolynomial (Fin b) L ⧸ equationIdeal ((H j).map (specializeGraphParameter y)))) :
    holds id (projectiveParam H i) (algebraMap L Ω ∘ y) ↔
      i ∈ liveIndices (fun a => (H a).map (specializeGraphParameter y)) ∧
      ∃ t, equationAtlasCheck solve (fun a => (H a).map (specializeGraphParameter y)) t = true := by
  simp only [projectiveParam, holds, overlapConj_base, liveParam_spec, overlapParam_spec,
    pairMeetingParam_spec, equation_atlas_check_iff solve ref correct]
  constructor
  · rintro ⟨hi, glue, meet, prime⟩
    refine ⟨hi, ⟨⟨i, hi⟩, ?_⟩, glue, meet⟩
    intro j hj
    have hp := (paramPrime_spec ref (Nat.zero_lt_of_lt j.isLt) y (H j)
      (geometric_radical (Ω := Ω) _ (sm j hj))).mp (prime j hj)
    exact ⟨(validJacobianInput_iff_quotient _).mpr
      ⟨prime_descent (Ω := Ω) _ hp, sm j hj⟩, hp⟩
  · rintro ⟨hi, ⟨_, good⟩, glue, meet⟩
    refine ⟨hi, glue, meet, ?_⟩
    intro j hj
    exact (paramPrime_spec ref (Nat.zero_lt_of_lt j.isLt) y (H j)
      (geometric_radical (Ω := Ω) _ (sm j hj))).mpr (good j hj).2

#print axioms projectiveParam_check
end Q473Plus.Effect.Atlas.Query
