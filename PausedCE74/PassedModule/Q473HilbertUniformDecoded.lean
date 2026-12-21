import Q473HilbertFrameDecoded
import Q473HilbertFrameUniform
import HilbertDecodedFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL
theorem hilbertUniformDecoded473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [DecidableEq L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n r : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback : PresentationCode K n)
    (W : Y.OpenCover.{0}) (F : HilbertReal24Frames u W L K n r orbit)
    (b : Spec (.of L) ⟶ Y) (lift : HilbertReal24Frames.LiftAt (U := W) b)
    (v : F.V (pullback u b)) (hv : v ≠ 0)
    (code : Fin r → PresentationCode K n)
    (passed : decide (∀ j ∈ F.frameCover473 b lift v,
      Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (code j) = true) = true) :
    ∃ i, Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit
      (decodeAtlas1113 fallback i)) (Empty.elim : Empty → ℂ) ∧
      (∀ j ∈ F.frameCover473 b lift v, i ≤ Encodable.encode (code j) ∧
        scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
          (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1) = Option.some i) ∧
      ∀ (param : HilbertParameterCode U p L (decodeAtlas1113 fallback i).1)
    (image : ∀ x : Fin (decodeAtlas1113 fallback i).1 → L, (decodeAtlas1113 fallback i).2.2.1.holds (id : K → K) x → ∃ y, param.encode y = x)

    (encode : ∀ y : markedPoints q L, (F.V (pullback u y.val) ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (act : ∀ y, HilbertFrameAction (id : K → K) orbit (encode y))
    (seed : ∀ a : hilbertChartPoints U p L,
      ∃ b, Joint.relation (decodeAtlas1113 fallback i).2.2.2 (id : K → K)
        (encode (H.classify _ (H.fibre (families a.1) a.2)) b) (param.localCode a)),
    ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      ∃ a : hilbertChartPoints U p L, ∃ b,
        encode (H.classify _ (H.fibre (families a.1) a.2)) b = z.val := by
  obtain ⟨i, semantic, uniform⟩ :=
    frameCertificateUniform473 fallback α field rep valid orbit F b lift v hv code passed
  refine ⟨i, semantic, uniform, ?_⟩
  intro param image encode act seed
  obtain ⟨j, hj⟩ := (F.frameCover473_spec b lift v).mpr hv
  exact hilbertFrameDecoded473 H u U p families α field rep valid orbit fallback
    (Encodable.encode (code j) + 1) i (uniform j hj).2 param image F.V encode act seed
end Q473Plus.Effect.Payload
