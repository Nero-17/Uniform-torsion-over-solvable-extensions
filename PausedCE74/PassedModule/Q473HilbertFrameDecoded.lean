import Q473HilbertFrameCertificate
import HilbertDecodedFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem hilbertFrameDecoded473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n r : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback : PresentationCode K n)
    (k i : ℕ)
    (hit : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
      (decodeAtlas1113 fallback) k = Option.some i)
    (param : HilbertParameterCode U p L (decodeAtlas1113 fallback i).1)
    (image : ∀ x : Fin (decodeAtlas1113 fallback i).1 → L, (decodeAtlas1113 fallback i).2.2.1.holds (id : K → K) x → ∃ y, param.encode y = x)
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (encode : ∀ y : markedPoints q L, (V (pullback u y.val) ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (act : ∀ y, HilbertFrameAction (id : K → K) orbit (encode y))
    (seed : ∀ a : hilbertChartPoints U p L,
      ∃ b, Joint.relation (decodeAtlas1113 fallback i).2.2.2 (id : K → K)
        (encode (H.classify _ (H.fibre (families a.1) a.2)) b) (param.localCode a)) :
    ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      ∃ a : hilbertChartPoints U p L, ∃ b,
        encode (H.classify _ (H.fibre (families a.1) a.2)) b = z.val := by
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) k
  rw [hit] at spec
  exact hilbertDecodedFrames H u U p families α field rep valid orbit
    (decodeAtlas1113 fallback i) spec.2.1 param image V encode act seed

#print axioms hilbertFrameDecoded473
end Q473Plus.Effect.Payload
