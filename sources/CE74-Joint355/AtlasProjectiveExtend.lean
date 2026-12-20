import AtlasParamStart
import AtlasParamPull

namespace Q473Plus.Effect.Atlas.Query
open Payload

set_option maxHeartbeats 3000000 in
theorem projectiveExtend {K : Type} [Field K] [Algebra K ℂ] {b c d : ℕ}
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (i : Fin b) (z : Fin c → ℂ)
    (f : Fin c → Fin d) (v : Fin d → ℂ) (hv : v ∘ f = z)
    (ok : holds id (projectiveParam T i) z)
    (ref : SimmonsTowsner ℂ)
    (prime : ∀ j, (∃ x : Fin b → ℂ, ∀ p ∈ (T j).map (specializeGraphParameter z),
      chartExpression x p = 0) →
      (chartIdealOver ℂ ((T j).map (specializeGraphParameter z))).IsPrime) :
    holds id (projectiveParam (fun j => (T j).map
      (fun p => p.relabel (Sum.map id f))) i) v := by
  have ez : algebraMap ℂ ℂ ∘ z = z := by funext j; simp
  rw [← ez] at ok
  simp only [projectiveParam, holds, overlapConj_base, liveParam, vanishes_spec,
    overlapParam_spec, pairMeetingParam_spec] at ok
  apply projectiveParam_start ref
  · simp only [specializeGraphParameter_relabel_list, hv]
    exact ok.1
  · simp only [specializeGraphParameter_relabel_list, hv]
    exact ok.2.1
  · simp only [specializeGraphParameter_relabel_list, hv]
    exact ok.2.2.1
  · simp only [specializeGraphParameter_relabel_list, hv]
    exact prime

#print axioms projectiveExtend
end Q473Plus.Effect.Atlas.Query
