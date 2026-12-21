import Q473HilbertActualGraphStable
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

theorem HilbertEmbeddedCones.actualGraphOrbit473
    (frame : hilbertChartPoints U p L → ((Fin r → L) ≃ₗ[L] (Fin r → L)))
    (x : Fin n → L) (t : Fin D.1 → L) :
    w.actualGraph473 x t ↔
      ∃ a : hilbertChartPoints U p L,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a = t ∧
        Query.holds (id : K → K) orbit (Sum.elim
          (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
            w.code (w.framed _) (frame a)) x) := by
  constructor
  · rintro ⟨a,b,rfl,ht⟩
    let y := H.classify _ (H.fibre (families a.1) a.2)
    let f := HilbertConeEncode.f (w.cones y) w.code (w.framed y)
    let act : HilbertFrameAction (id : K → K) orbit f :=
      ⟨w.I,w.arity,w.cones y,w.admissible,w.code,
        HilbertConeEncode.rep (w.cones y) w.code (w.framed y),w.test⟩
    exact ⟨a,ht,act.action.1 (frame a) b⟩
  · rintro ⟨a,ht,ho⟩
    exact w.actualGraphStable473 _ x t ⟨a,frame a,rfl,ht⟩ ho

theorem HilbertEmbeddedCones.precheckGraph473
    (frame : hilbertChartPoints U p L → ((Fin r → L) ≃ₗ[L] (Fin r → L))) :
    (∀ x t, Joint.relation D.2.2.2 (id : K → K) x t ↔ w.actualGraph473 x t) ↔
    (∀ (x : Fin n → L) (t : Fin D.1 → L),
      Joint.relation D.2.2.2 (id : K → K) x t ↔
      ∃ a : hilbertChartPoints U p L,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a = t ∧
        Query.holds (id : K → K) orbit (Sum.elim
          (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
            w.code (w.framed _) (frame a)) x)) := by
  constructor
  · exact fun h x t => (h x t).trans (w.actualGraphOrbit473 frame x t)
  · exact fun h x t => (h x t).trans (w.actualGraphOrbit473 frame x t).symm

#print axioms HilbertEmbeddedCones.actualGraphOrbit473
#print axioms HilbertEmbeddedCones.precheckGraph473
end
end Q473Plus.Effect.Payload
