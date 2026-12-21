import Q473HilbertFrameUnique
import HilbertChartCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

attribute [local instance] HilbertSharedAtlas.ag HilbertSharedAtlas.mod HilbertSharedAtlas.fd
theorem hilbertConesUnique473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    (cones : HilbertChartCones (L := L) H u U p families r valid orbit
      (decodeAtlas1113 fallback i)) :
    ∃ w : HilbertSharedAtlas (L := L) H u U p families r valid orbit
        (decodeAtlas1113 fallback i),
      ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
        ∃! y : markedPoints q L,
          (∃ a : hilbertChartPoints U p L, H.classify _ (H.fibre (families a.1) a.2) = y) ∧
          ∃ b, w.encode _ (pullback.fst u y.val) (pullback.snd u y.val) b = z.val := by
  have spec := scanOrbit1113_spec (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) k
  rw [hit] at spec
  obtain ⟨rel⟩ := HilbertChartCones.relative H u U p families r valid orbit
    (decodeAtlas1113 fallback i) α field rep spec.2.1 cones
  obtain ⟨w⟩ := HilbertRelativeAtlas.shared H u U p families r valid orbit
    (decodeAtlas1113 fallback i) α field rep spec.2.1 rel
  exact ⟨w, hilbertFrameUnique473 H u U p families α field rep valid orbit fallback k i hit w⟩

#print axioms hilbertConesUnique473
end Q473Plus.Effect.Payload
