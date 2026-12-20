import HilbertSeedAtlas
import HilbertFieldStable
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem hilbertDecodedFrames {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n r : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (param : HilbertParameterCode U p L D.1)
    (image : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∃ y, param.encode y = x)
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (encode : ∀ y : markedPoints q L, (V (pullback u y.val) ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (act : ∀ y, HilbertFrameAction (id : K → K) orbit (encode y))
    (seed : ∀ a : hilbertChartPoints U p L,
      ∃ b, Joint.relation D.2.2.2 (id : K → K)
        (encode (H.classify _ (H.fibre (families a.1) a.2)) b) (param.localCode a)) :
    ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      ∃ a : hilbertChartPoints U p L, ∃ b,
        encode (H.classify _ (H.fibre (families a.1) a.2)) b = z.val := by
  have correct := fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
  have check := (Query.orbitSentence_spec (id : K → K) 1 valid orbit D
    (Empty.elim : Empty → L)).mp ((correct _).mp ok)
  intro z
  obtain ⟨t,ht⟩ := check.full z.val z.property
  obtain ⟨a,ha⟩ := param.cover image t (check.target _ _ ht)
  obtain ⟨b,hb⟩ := seed a
  rw [ha] at hb
  obtain ⟨e,he⟩ := (act _).reflect b z.val (check.fiber _ _ _ hb ht)
  exact ⟨a,b.trans e,he⟩
end Q473Plus.Effect.Payload
