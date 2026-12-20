import AtlasProjectiveParam

namespace Q473Plus.Effect.Atlas.Query
open Payload
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {b c : ℕ}

theorem projectiveParam_start (ref : SimmonsTowsner Ω)
    (H : Fin b → List (Formula K (Fin b ⊕ Fin c))) (i : Fin b) (z : Fin c → Ω)
    (live : ∃ x : Fin b → Ω, ∀ p ∈ (H i).map (specializeGraphParameter z),
      chartExpression x p = 0)
    (glue : holds (algebraMap Ω Ω)
      (overlapAtlasQuery 1 (fun j => (H j).map (specializeGraphParameter z)))
      (Empty.elim : Empty → Ω))
    (meet : holds (algebraMap Ω Ω)
      (pairMeetingQuery 1 (fun j => (H j).map (specializeGraphParameter z)))
      (Empty.elim : Empty → Ω))
    (prime : ∀ j, (∃ x : Fin b → Ω, ∀ p ∈ (H j).map (specializeGraphParameter z),
      chartExpression x p = 0) →
      (chartIdealOver Ω ((H j).map (specializeGraphParameter z))).IsPrime) :
    holds id (projectiveParam H i) z := by
  have ez : algebraMap Ω Ω ∘ z = z := by funext j; simp
  rw [← ez]
  simp only [projectiveParam, holds, overlapConj_base, liveParam, vanishes_spec,
    overlapParam_spec, pairMeetingParam_spec]
  refine ⟨live, glue, meet, ?_⟩
  intro j hj
  have hp := prime j hj
  exact (paramPrime_spec ref (Nat.zero_lt_of_lt j.isLt) z (H j) hp.isRadical).mpr hp

#print axioms projectiveParam_start
end Q473Plus.Effect.Atlas.Query
