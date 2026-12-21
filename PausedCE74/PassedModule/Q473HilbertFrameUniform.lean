import Q473HilbertFrameCertificate
import Q473HilbertSearchCode

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem frameCertificateUniform473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    ∃ i, Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit
      (decodeAtlas1113 fallback i)) (Empty.elim : Empty → ℂ) ∧
      ∀ j ∈ F.frameCover473 b lift v, i ≤ Encodable.encode (code j) ∧
        scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
          (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1) = Option.some i := by
  obtain ⟨_, _, _, i, _, _, semantic, before⟩ :=
    frameCertificate473 fallback α field rep valid orbit F b lift v hv code passed
  have hit := (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
    (Query.orbitSentence 1 valid orbit (decodeAtlas1113 fallback i))).mpr semantic
  have checked := of_decide_eq_true passed
  refine ⟨i, semantic, ?_⟩
  intro j hj
  have here : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit
      (decodeAtlas1113 fallback (Encodable.encode (code j))) = true := by
    simpa [decodeAtlas1113] using checked j hj
  have bound : i ≤ Encodable.encode (code j) :=
    Nat.le_of_not_gt (fun h => before _ h here)
  refine ⟨bound, ?_⟩
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1)
  cases e : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
      (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1) with
  | none =>
    rw [e] at spec
    exact (spec _ (Nat.lt_succ_self _) here).elim
  | some k =>
    rw [e] at spec
    have same : k = i := Nat.le_antisymm
      (Nat.le_of_not_gt (fun h => spec.2.2 i h hit))
      (Nat.le_of_not_gt (fun h => before k h spec.2.1))
    exact congrArg Option.some same

end Q473Plus.Effect.Payload
