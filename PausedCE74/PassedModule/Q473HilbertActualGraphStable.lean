import Q473HilbertCoverAllFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q} {u : E ⟶ Y} {U : X.OpenCover.{0}}
    {p : X ⟶ Spec (.of K)} {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)

def HilbertEmbeddedCones.actualGraph473 (x : Fin n → L) (t : Fin D.1 → L) : Prop :=
  ∃ (a : hilbertChartPoints U p L) (b : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
      w.code (w.framed _) b = x ∧
    (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a = t

theorem HilbertEmbeddedCones.actualGraphStable473
    (x z : Fin n → L) (t : Fin D.1 → L) (hx : w.actualGraph473 x t)
    (h : Query.holds (id : K → K) orbit (Sum.elim x z)) :
    w.actualGraph473 z t := by
  obtain ⟨a,b,rfl,ht⟩ := hx
  let y := H.classify _ (H.fibre (families a.1) a.2)
  let f := HilbertConeEncode.f (w.cones y) w.code (w.framed y)
  let act : HilbertFrameAction (id : K → K) orbit f :=
    ⟨w.I,w.arity,w.cones y,w.admissible,w.code,
      HilbertConeEncode.rep (w.cones y) w.code (w.framed y),w.test⟩
  obtain ⟨e,he⟩ := act.reflect b z h
  exact ⟨a,b.trans e,he,ht⟩

theorem HilbertEmbeddedCones.actualGraphCover473
    (realizes : ∀ (x : Fin n → L) (t : Fin D.1 → L),
      Joint.relation D.2.2.2 (id : K → K) x t ↔ w.actualGraph473 x t)
    (x : markedPoints p L) :
    ∃ a : hilbertChartPoints U p L, chartImage U p a = x ∧
      ∀ b : (Fin r → L) ≃ₗ[L] (Fin r → L),
        let y := H.classify _ (H.fibre (families a.1) a.2)
        let z := HilbertConeEncode.f (w.cones y) w.code (w.framed y) b
        Query.holds (id : K → K) valid z ∧
          Joint.relation D.2.2.2 (id : K → K) z
            ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  refine w.coverAllFrames473 ?_ x
  intro x' z t hx ho
  exact (realizes z t).mpr (w.actualGraphStable473 x' z t ((realizes x' t).mp hx) ho)

#print axioms HilbertEmbeddedCones.actualGraphStable473
#print axioms HilbertEmbeddedCones.actualGraphCover473
end
end Q473Plus.Effect.Payload
