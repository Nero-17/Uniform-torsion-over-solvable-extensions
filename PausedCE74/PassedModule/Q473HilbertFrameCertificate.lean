import Q473HilbertFrameCover
import Q473HilbertSearchCode

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem frameCertificate473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [DecidableEq L]
    {n r : ℕ} [Encodable (PresentationCode K n)]
    (fallback : PresentationCode K n) (α : K) (field : Coeff)
    (rep : Payload.Represents field α)
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    {S A : Scheme.{0}} {h : A ⟶ S} {U : S.OpenCover.{0}}
    (F : HilbertReal24Frames h U L K n r orbit)
    (b : Spec (.of L) ⟶ S) (lift : HilbertReal24Frames.LiftAt (U := U) b)
    (v : F.V (pullback h b)) (hv : v ≠ 0)
    (code : Fin r → PresentationCode K n)
    (passed : decide (∀ j ∈ F.frameCover473 b lift v,
      Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (code j) = true) = true) :
    (∀ j, F.liftedFrame b lift v j ≠ 0 →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code j))
        (Empty.elim : Empty → ℂ)) ∧
    ∃ j ∈ F.frameCover473 b lift v, ∃ i ≤ Encodable.encode (code j),
      scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1)  = Option.some i ∧
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit
        (decodeAtlas1113 fallback i)) (Empty.elim : Empty → ℂ) ∧
      ∀ l < i, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback l) ≠ true := by
  have checked := of_decide_eq_true passed
  constructor
  · intro j hj
    exact (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit (code j))).mp
        (checked j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  obtain ⟨j,hj⟩ := (F.frameCover473_spec b lift v).mpr hv
  refine ⟨j,hj,?_⟩
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1)
  cases e : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
      (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1) with
  | none =>
    rw [e] at spec
    apply False.elim
    apply spec _ (Nat.lt_succ_self (Encodable.encode (code j)))
    simpa [decodeAtlas1113] using checked j hj
  | some i =>
    rw [e] at spec
    refine ⟨i, Nat.le_of_lt_succ spec.1, ?_, ?_, spec.2.2⟩
    · first | rfl | exact e
    · exact (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
        (Query.orbitSentence 1 valid orbit (decodeAtlas1113 fallback i))).mp spec.2.1

#print axioms frameCertificate473
end Q473Plus.Effect.Payload

